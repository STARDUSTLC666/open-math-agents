import StageThreeCauchy
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution

/-! Taylor coefficients as an algebraic power series. -/
noncomputable section
namespace OMA.StageThreeTaylor
open Finset Filter
open scoped Topology PowerSeries

def jet (c : ℂ) (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk (StageThreeCauchy.coeff f c)

@[simp] theorem coeff_jet (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (jet c f) = iteratedDeriv n f c / n.factorial := by
  simp [jet, StageThreeCauchy.coeff]

theorem cong {c : ℂ} {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 c] g) : jet c f = jet c g := by
  ext n
  rw [coeff_jet, coeff_jet, h.iteratedDeriv_eq]

@[simp] theorem constant (c a : ℂ) : jet c (fun _ => a) = PowerSeries.C a := by
  ext n
  rcases n with _ | n
  · simp
  · simp [iteratedDeriv_const]

@[simp] theorem center (c : ℂ) (f : ℂ → ℂ) :
    PowerSeries.constantCoeff (jet c f) = f c := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp] theorem identity : jet 0 (fun x => x) = PowerSeries.X := by
  ext n
  rw [coeff_jet, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  by_cases h : n = 1
  · simp [h]
  · simp [h]

theorem add {c : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) :
    jet c (fun x => f x + g x) = jet c f + jet c g := by
  ext n
  simp only [map_add, coeff_jet, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem sub {c : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) :
    jet c (fun x => f x - g x) = jet c f - jet c g := by
  ext n
  simp only [map_sub, coeff_jet, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem mul {c : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) :
    jet c (fun x => f x * g x) = jet c f * jet c g := by
  ext n
  rw [coeff_jet, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun p => PowerSeries.coeff p.1 (jet c f) * PowerSeries.coeff p.2 (jet c g)),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [coeff_jet]
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have hfac (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

theorem pow {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c) (k : ℕ) :
    jet c (fun x => f x ^ k) = jet c f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    rw [mul (f := fun x => f x ^ k) (hf.pow k) hf, ih]

theorem sum {ι : Type*} {c : ℂ} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) c) :
    jet c (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, jet c (f i) := by
  ext n
  simp only [map_sum, coeff_jet, iteratedDeriv_fun_sum (fun i hi => (hf i hi).contDiffAt),
    Finset.sum_div]

theorem inv {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c) (hn : f c ≠ 0) :
    jet c (fun x => (f x)⁻¹) = (jet c f)⁻¹ := by
  have hc : PowerSeries.constantCoeff (jet c f) ≠ 0 := by simpa using hn
  suffices hs : (jet c (fun x => (f x)⁻¹)) * jet c f = 1 by
    simpa using (PowerSeries.eq_mul_inv_iff_mul_eq hc).2 hs
  rw [← mul (f := fun x => (f x)⁻¹) (hf.inv hn) hf]
  have h : jet c (fun x => (f x)⁻¹ * f x) = jet c (fun _ => 1) := by
    apply cong
    have hh : ∀ᶠ x in 𝓝 c, f x ≠ 0 :=
      hf.continuousAt.tendsto.eventually (eventually_ne_nhds hn)
    filter_upwards [hh] with x hx using inv_mul_cancel₀ hx
  simpa using h

theorem div {c : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c)
    (hgn : g c ≠ 0) :
    jet c (fun x => f x / g x) = jet c f * (jet c g)⁻¹ := by
  simp only [div_eq_mul_inv]
  rw [mul (g := fun x => (g x)⁻¹) hf (hg.inv hgn), inv hg hgn]

theorem shift (f : ℂ → ℂ) (c : ℂ) : jet 0 (fun x => f (c + x)) = jet c f := by
  ext n
  rw [coeff_jet, coeff_jet]
  simp only [iteratedDeriv_comp_const_add, add_zero]

theorem expLinear (a : ℂ) : jet 0 (fun x => Complex.exp (a*x)) =
    PowerSeries.rescale a (PowerSeries.exp ℂ) := by
  ext n
  rw [coeff_jet, iteratedDeriv_cexp_const_mul]
  simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]

private theorem below_pow {g f : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0)
    (hf : AnalyticAt ℂ f 0) {n j : ℕ} (hj : j < n) :
    PowerSeries.coeff j (jet 0 (fun z => g z ^ n * f z)) = 0 := by
  have h1 : (1:ℕ) ≤ analyticOrderAt g 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).2
    intro i hi
    have : i = 0 := by omega
    simpa [this] using h0
  obtain ⟨G, hG, hgf⟩ := (natCast_le_analyticOrderAt hg).1 h1
  have ha : AnalyticAt ℂ (fun z => g z ^ n * f z) 0 := (hg.pow n).mul hf
  have hn : n ≤ analyticOrderAt (fun z => g z ^ n * f z) 0 := by
    apply (natCast_le_analyticOrderAt ha).2
    refine ⟨fun z => G z ^ n * f z, (hG.pow n).mul hf, ?_⟩
    filter_upwards [hgf] with z hz
    simp only [pow_one, smul_eq_mul] at hz
    rw [hz, mul_pow, smul_eq_mul, mul_assoc]
  rw [coeff_jet, (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).1 hn j hj, zero_div]

/-- A Taylor coefficient of a composition only uses the corresponding finite jets. -/
theorem comp_zero {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h0 : g 0 = 0) : jet 0 (fun z => f (g z)) = (jet 0 f).subst (jet 0 g) := by
  have hsub : PowerSeries.HasSubst (jet 0 g) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    change PowerSeries.constantCoeff (jet 0 g) = 0
    simpa using h0
  have ht := hg.continuousAt.tendsto
  rw [h0] at ht
  ext n
  obtain ⟨F, hF, hr⟩ := hf.exists_eventuallyEq_sum_add_pow_mul (n+1)
  let t (i : ℕ) (z : ℂ) := (iteratedDeriv i f 0 / i.factorial) * g z ^ i
  have ha (i : ℕ) : AnalyticAt ℂ (t i) 0 := analyticAt_const.mul (hg.pow i)
  have he : (fun z => f (g z)) =ᶠ[𝓝 0]
      fun z => (∑ i ∈ range (n+1), t i z) + g z ^ (n+1) * F (g z) := by
    filter_upwards [ht.eventually hr] with z hz
    dsimp only [t]
    rw [hz, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul]
    ring
  have hFc : AnalyticAt ℂ (fun z => F (g z)) 0 := (h0.symm ▸ hF : AnalyticAt ℂ F (g 0)).comp hg
  have hr0 := below_pow hg h0 hFc (Nat.lt_succ_self n)
  have hsum : AnalyticAt ℂ (fun z => ∑ i ∈ range (n+1), t i z) 0 :=
    Finset.analyticAt_fun_sum _ (fun i _ => ha i)
  rw [cong he, add (f := fun z => ∑ i ∈ range (n+1), t i z)
    (g := fun z => g z ^ (n+1) * F (g z)) hsum ((hg.pow _).mul hFc),
    map_add, hr0, add_zero, sum _ t (fun i _ => ha i), map_sum,
    PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset _ (s := range (n+1))]
  · apply Finset.sum_congr rfl
    intro i _
    dsimp only [t]
    rw [mul (f := fun _ => iteratedDeriv i f 0 / i.factorial) (g := fun z => g z^i)
      analyticAt_const (hg.pow i), constant, pow hg, PowerSeries.coeff_C_mul, coeff_jet, smul_eq_mul]
  · intro k hk
    by_contra ho
    have hn : n < k := by simpa [Finset.mem_range, not_lt] using ho
    have hz : PowerSeries.coeff n (jet 0 g ^ k) = 0 := by
      rw [← pow hg, ← show (fun z => g z ^ k * (fun _ => (1:ℂ)) z) = (fun z => g z ^ k) by simp]
      exact below_pow hg h0 analyticAt_const hn
    apply hk
    change _ • PowerSeries.coeff n (jet 0 g ^ k) = 0
    rw [hz, smul_zero]

end OMA.StageThreeTaylor

#print axioms OMA.StageThreeTaylor.mul
#print axioms OMA.StageThreeTaylor.div
#print axioms OMA.StageThreeTaylor.expLinear
#print axioms OMA.StageThreeTaylor.comp_zero
