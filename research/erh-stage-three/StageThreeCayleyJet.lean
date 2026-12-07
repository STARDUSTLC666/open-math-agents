import StageThreeTaylor
import StageThreeRationalAnalytic
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! Substitution by the centered Cayley coordinate, with explicit finite coefficient weights. -/
noncomputable section
namespace OMA.StageThreeCayleyJet
open StageThreeTaylor Finset Filter GridConjugation
open scoped PowerSeries Topology

local notation "PS" => ℂ⟦X⟧
local notation "ℭ" => PowerSeries.C
local notation "𝑋" => PowerSeries.X

def delta (w : ℂ) : ℂ := coord w - 2

def G : PS := ℭ 3 * PowerSeries.X * PowerSeries.mk 1

theorem delta_zero : delta 0 = 0 := by norm_num [delta, coord]

private theorem delta_analytic : AnalyticAt ℂ delta 0 := by
  unfold delta coord
  fun_prop (disch := norm_num)

private theorem one_sub_inv : (1-(𝑋:PS))⁻¹ = PowerSeries.mk 1 := by
  have h : PowerSeries.constantCoeff (1-(𝑋:PS)) ≠ 0 := by simp
  apply Eq.symm
  suffices hp : (PowerSeries.mk 1 : PS) * (1-𝑋) = 1 by
    simpa using (PowerSeries.eq_mul_inv_iff_mul_eq h).2 hp
  exact PowerSeries.mk_one_mul_one_sub_eq_one ℂ

theorem jet_delta : jet 0 delta = G := by
  have hn : AnalyticAt ℂ (fun w : ℂ => 3*w) 0 := by fun_prop
  have hd : AnalyticAt ℂ (fun w : ℂ => 1-w) 0 := by fun_prop
  have hh : delta =ᶠ[𝓝 0] fun w => (3*w)/(1-w) := by
    filter_upwards [eventually_ne_nhds (by norm_num : (0:ℂ) ≠ 1)] with w hw
    have hy : (1:ℂ)-w ≠ 0 := sub_ne_zero.mpr hw.symm
    unfold delta coord
    field_simp [hy]
    ring
  rw [cong hh, StageThreeTaylor.div (f := fun w => 3*w) (g := fun w => 1-w) hn hd (by norm_num)]
  rw [StageThreeTaylor.mul (f := fun _ => 3) (g := fun w => w) analyticAt_const (by fun_prop),
    StageThreeTaylor.sub (f := fun _ => 1) (g := fun w => w) analyticAt_const (by fun_prop),
    constant, constant, identity, map_one, one_sub_inv, G]

theorem cayley (d : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 2) :
    jet 0 (fun w => (1-w)^d * (coord w-1) * f (coord w)) =
      (1-𝑋)^d * (1+G) * (jet 2 f).subst G := by
  have htranslate : AnalyticAt ℂ (fun z : ℂ => 2+z) 0 := by fun_prop
  have hfa : AnalyticAt ℂ f ((fun z : ℂ => 2+z) 0) := by simpa using hf
  have hs : AnalyticAt ℂ (fun z => f (2+z)) 0 := hfa.comp htranslate
  have hfc : AnalyticAt ℂ (fun w => f (2+delta w)) 0 := by
    have ht : AnalyticAt ℂ (fun z => f (2+z)) (delta 0) := by simpa only [delta_zero] using hs
    exact ht.comp delta_analytic
  have ha : AnalyticAt ℂ (fun w : ℂ => 1-w) 0 := by fun_prop
  have hb : AnalyticAt ℂ (fun w : ℂ => 1+delta w) 0 := analyticAt_const.add delta_analytic
  have he : (fun w => (1-w)^d * (coord w-1) * f (coord w)) =
      fun w => (1-w)^d * (1+delta w) * f (2+delta w) := by
    funext w
    rw [show 2+delta w = coord w by unfold delta; ring,
      show 1+delta w = coord w-1 by unfold delta; ring]
  rw [he, StageThreeTaylor.mul (f := fun w => (1-w)^d * (1+delta w))
    (g := fun w => f (2+delta w)) ((ha.pow d).mul hb) hfc,
    StageThreeTaylor.mul (f := fun w => (1-w)^d) (g := fun w => 1+delta w) (ha.pow d) hb,
    StageThreeTaylor.pow ha, StageThreeTaylor.sub (f := fun _ => 1) (g := fun w => w)
      analyticAt_const (by fun_prop),
    StageThreeTaylor.add (f := fun _ => 1) (g := delta) analyticAt_const delta_analytic,
    comp_zero (f := fun z => f (2+z)) hs delta_analytic delta_zero,
    constant, identity, map_one, jet_delta, shift]

theorem coeff_G_pow (j k : ℕ) : PowerSeries.coeff j (G^k) =
    if k = 0 then (if j = 0 then 1 else 0)
    else if k ≤ j then (3:ℂ)^k * ((j-1).choose (k-1):ℂ) else 0 := by
  cases k with
  | zero => simp [PowerSeries.coeff_one]
  | succ k =>
    simp only [Nat.succ_ne_zero, if_false]
    have h : G^(k+1) = ℭ ((3:ℂ)^(k+1)) * (PowerSeries.mk 1)^(k+1) * 𝑋^(k+1) := by
      simp only [G, mul_pow, map_pow]; ring
    rw [h, PowerSeries.coeff_mul_X_pow']
    split_ifs with hj
    · rw [PowerSeries.coeff_C_mul, PowerSeries.mk_one_pow_eq_mk_choose_add,
        PowerSeries.coeff_mk, Nat.add_sub_cancel]
      have hkj : k+(j-(k+1)) = j-1 := by omega
      simp [hkj]
    · rfl

theorem coeff_subst (p : PS) (j : ℕ) : PowerSeries.coeff j (p.subst G) =
    ∑ k ∈ range (j+1), (PowerSeries.coeff k p) * PowerSeries.coeff j (G^k) := by
  have h : PowerSeries.HasSubst G := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    change PowerSeries.constantCoeff G = 0
    simp [G]
  rw [PowerSeries.coeff_subst' h, finsum_eq_sum_of_support_subset _ (s := range (j+1))]
  · simp only [smul_eq_mul]
  · intro k hk
    by_contra hkr
    have hlt : j < k := by simpa [Finset.mem_range, not_lt] using hkr
    apply hk
    change PowerSeries.coeff k p • PowerSeries.coeff j (G^k) = 0
    rw [coeff_G_pow, if_neg (by omega), if_neg (by omega), smul_zero]

end OMA.StageThreeCayleyJet

#print axioms OMA.StageThreeCayleyJet.cayley
#print axioms OMA.StageThreeCayleyJet.coeff_G_pow
#print axioms OMA.StageThreeCayleyJet.coeff_subst
