import StageThreePeriodic
import StageTwoQuadraticDeriv
import Mathlib.Analysis.SumIntegralComparisons

/-! The approximation of the site germ for all quadratic rows with a proved Dirichlet factorization. -/
noncomputable section
namespace OMA.StageThreeQuadraticAnalytic
open Complex Metric Set NumberField StageThreeHurwitz StageThreeRationalAnalytic StageThreePeriodic
open GridConjugation (coord)
open scoped Topology

/-- Compare an L-series with coefficients bounded by one to the real zeta series. -/
theorem bounded_LSeries_norm {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    {s : ℂ} (hs : 13/11 ≤ s.re) : ‖LSeries a s‖ ≤ 7 := by
  have hr : 1 < s.re := lt_of_lt_of_le (by norm_num) hs
  have hpow := (Real.summable_nat_rpow (p := -s.re)).mpr (by linarith)
  have he (n : ℕ) : (↑n:ℝ) ^ (-s.re) = 1/(n:ℝ)^s.re := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
  have hf (n : ℕ) : ‖LSeries.term a s n‖ ≤ (n:ℝ)^(-s.re) := by
    rw [LSeries.norm_term_eq]
    split_ifs
    · positivity
    · rw [he]; exact div_le_div_of_nonneg_right (ha n) (by positivity)
  have hsumnorm := hpow.of_nonneg_of_le (fun _ => norm_nonneg _) hf
  have hsumtail : (∑' n : ℕ, ((n:ℝ))^(-s.re)) =
      1 + ∑' n : ℕ, ((n+1+1:ℕ):ℝ)^(-s.re) := by
    rw [← hpow.sum_add_tsum_nat_add 2]
    norm_num [Finset.sum_range_succ, Real.zero_rpow, show s.re ≠ 0 by linarith, Nat.add_assoc]
  have hanti : AntitoneOn (fun x : ℝ => x^(-s.re)) (Ici (1:ℝ)) :=
    fun _ hx _ _ h => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) h (by linarith)
  have hint := integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) (by norm_num : (0:ℝ) < 1)
  have h : (∑' n : ℕ, ((n+1+1:ℕ):ℝ)^(-s.re)) ≤ ∫ x in Ioi (1:ℝ), x^(-s.re) := by
    have h1 : ((1:ℕ):ℝ) = 1 := by norm_num
    have hh := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x^(-s.re)) 1
      (h1.symm ▸ hanti) (h1.symm ▸ hint) (fun x hx => Real.rpow_nonneg (by
        have hx' : ((1:ℕ):ℝ) < x := hx
        linarith only [h1,hx']) _)
    simpa only [h1] using hh
  rw [integral_Ioi_rpow_of_lt (by linarith : -s.re < -1) (by norm_num : (0:ℝ) < 1)] at h
  rw [Real.one_rpow, show -(1:ℝ)/(-s.re+1) = 1/(s.re-1) by
    rw [show -s.re+1 = -(s.re-1) by ring, div_neg, neg_div, neg_neg]] at h
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsumnorm).trans ((hsumnorm.tsum_le_tsum hf hpow).trans ?_)
  rw [hsumtail]
  have hd : 1/(s.re-1) ≤ (11:ℝ)/2 :=
    (div_le_iff₀ (by linarith : 0 < s.re-1)).mpr (by linarith only [hs])
  linarith only [h, hd]

variable {q : ℕ} [NeZero q]

def quadraticApprox (χ : ZMod q → ℂ) (w : ℂ) : ℂ :=
  (1-w)^7 * (coord w - 1) * (approximation 1 512 (coord w) *
    approximationPeriodic χ 512 (coord w))

private theorem zeta_approx {s : ℂ} (hr : 13/11 ≤ s.re) (hn : ‖s‖ ≤ 4) :
    ‖dedekindZeta ℚ s - approximation 1 512 s‖ ≤ 1/2^55 := by
  have h := approximation_error_small (a := 1) (by linarith : 1 < s.re) hn
    (by norm_num) 512 (by norm_num)
  rw [← rational_series (by linarith : 1 < s.re)] at h
  exact h.trans (by norm_num)

private theorem chi_norm (χ : ZMod q → ℂ) (hχ : ∀ j, ‖χ j‖ ≤ 1)
    {s : ℂ} (hr : 13/11 ≤ s.re) : ‖ZMod.LFunction χ s‖ ≤ 7 := by
  rw [ZMod.LFunction_eq_LSeries χ (by linarith : 1 < s.re)]
  exact bounded_LSeries_norm (fun n => hχ n) hr

private theorem approx_norm {s : ℂ} (hr : 13/11 ≤ s.re) (hn : ‖s‖ ≤ 4) :
    ‖approximation 1 512 s‖ ≤ 8 := by
  have hz : ‖dedekindZeta ℚ s‖ ≤ 7 := by
    rw [StageTwoMoment.rat_series]
    exact bounded_LSeries_norm (fun _ => by simp) hr
  have hh' := norm_sub_norm_le (approximation 1 512 s) (dedekindZeta ℚ s)
  rw [norm_sub_rev] at hh'
  have e := zeta_approx hr hn
  linarith only [e, hz, hh']

variable (K : Type) [Field K] [NumberField K]

theorem quadratic_circle_error (χ : ZMod q → ℂ) (hχ : ∀ j, ‖χ j‖ ≤ 1)
    (hk : Module.finrank ℚ K = 2) (hc : StageTwoQuadraticFactor.Counts K χ)
    {w : ℂ} (hw : ‖w‖ ≤ 3/8) :
    ‖GridConjugation.arithmeticGerm K w - quadraticApprox χ w‖ ≤ 1/2^45 := by
  obtain ⟨_, hr, hn⟩ := cayley_bounds hw
  let s := coord w
  have hre : 1 < s.re := by linarith [hr]
  have ha := zeta_approx hr hn
  have hb := error_periodic hχ hre hn (N := 512) (by norm_num)
  have hb' : ‖ZMod.LFunction χ s - approximationPeriodic χ 512 s‖ ≤ 1/2^55 :=
    hb.trans (by norm_num)
  have hprod : ‖dedekindZeta ℚ s * ZMod.LFunction χ s -
      approximation 1 512 s * approximationPeriodic χ 512 s‖ ≤ 15/2^55 := by
    rw [show dedekindZeta ℚ s * ZMod.LFunction χ s -
        approximation 1 512 s * approximationPeriodic χ 512 s =
        (dedekindZeta ℚ s - approximation 1 512 s) * ZMod.LFunction χ s +
          approximation 1 512 s * (ZMod.LFunction χ s - approximationPeriodic χ 512 s) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul ha (chi_norm χ hχ hr) (norm_nonneg _) (by norm_num))
      (mul_le_mul (approx_norm hr hn) hb' (norm_nonneg _) (by norm_num))).trans_eq (by norm_num)
  have hf : ‖(1-w)^7 * (s-1)‖ ≤ 50 := by
    rw [norm_mul, norm_pow]
    have h₁ : ‖(1:ℂ)-w‖ ≤ 11/8 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have h₂ : ‖s - 1‖ ≤ 5 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hn])
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₁ 7) h₂ (norm_nonneg _) (by positivity)).trans
      (by norm_num)
  have hz := StageTwoQuadraticFactor.zeta_eq K χ hc hre
  change dedekindZeta K (coord w) = _ at hz
  have he : GridConjugation.arithmeticGerm K w - quadraticApprox χ w =
      ((1-w)^7 * (s-1)) * (dedekindZeta ℚ s * ZMod.LFunction χ s -
        approximation 1 512 s * approximationPeriodic χ 512 s) := by
    simp only [GridConjugation.arithmeticGerm, hk, Nat.reduceAdd, hz, quadraticApprox, s]
    ring
  rw [he, norm_mul]
  exact (mul_le_mul hf hprod (norm_nonneg _) (by norm_num)).trans
    (by norm_num : 50*(15/2^55:ℝ) ≤ 1/2^45)

private theorem both_analytic (χ : ZMod q → ℂ) (hk : Module.finrank ℚ K = 2)
    (hc : StageTwoQuadraticFactor.Counts K χ) {w : ℂ} (hw : ‖w‖ ≤ 3/8) :
    AnalyticAt ℂ (GridConjugation.arithmeticGerm K) w ∧ AnalyticAt ℂ (quadraticApprox χ) w := by
  obtain ⟨h1, hr, _⟩ := cayley_bounds hw
  have hre : 1 < (coord w).re := by linarith
  have hcoord : AnalyticAt ℂ coord w := by
    unfold coord
    fun_prop (disch := exact sub_ne_zero.mpr h1.symm)
  have hsne : coord w ≠ 1 := by
    intro h
    rw [h, one_re] at hre
    exact lt_irrefl _ hre
  have hl' : DifferentiableOn ℂ (ZMod.LFunction χ) {s : ℂ | s ≠ 1} := fun s hs =>
    (ZMod.differentiableAt_LFunction χ s (Or.inl hs)).differentiableWithinAt
  have hl := hl'.analyticAt (isOpen_ne.mem_nhds hsne)
  have hza := zeta_analytic hre
  have hfac : AnalyticAt ℂ (fun u => (1-u)^7 * (coord u - 1)) w :=
    (by fun_prop : AnalyticAt ℂ (fun u : ℂ => (1-u)^7) w).mul (hcoord.sub analyticAt_const)
  constructor
  · have hgood : ∀ᶠ u in 𝓝 w, 1 < (coord u).re :=
      hcoord.continuousAt.tendsto.eventually (p := fun s : ℂ => 1 < s.re)
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)
    have hg : GridConjugation.arithmeticGerm K =ᶠ[𝓝 w]
        fun u => ((1-u)^7 * (coord u - 1)) * (dedekindZeta ℚ (coord u) * ZMod.LFunction χ (coord u)) := by
      filter_upwards [hgood] with u hu
      simp only [GridConjugation.arithmeticGerm, hk, Nat.reduceAdd,
        StageTwoQuadraticFactor.zeta_eq K χ hc hu, mul_assoc]
    exact (hfac.mul ((hza.comp hcoord).mul (hl.comp hcoord))).congr hg.symm
  · exact hfac.mul (((approximation_analytic (by norm_num) 512 hsne).comp hcoord).mul
      ((approximationPeriodic_analytic χ 512 hsne).comp hcoord))

/-- Same guarantee for any quadratic row whose periodic factor has already been identified. -/
theorem quadratic_scaled_error (χ : ZMod q → ℂ) (hχ : ∀ j, ‖χ j‖ ≤ 1)
    (hk : Module.finrank ℚ K = 2) (hc : StageTwoQuadraticFactor.Counts K χ)
    (j : ℕ) (hj : j < 27) :
    ‖StageThreeInverse.scaled K j -
      (((3/4:ℝ)^j : ℝ):ℂ) * StageThreeCauchy.coeff (quadraticApprox χ) 0 j‖ ≤ 1/2^19 := by
  apply scaled_error_of_circle (error := 1/2^45)
  · exact fun w hw => both_analytic K χ hk hc hw
  · exact fun w hw => quadratic_circle_error K χ hχ hk hc hw
  · have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show j ≤ 26 by omega)
    linarith only [h]

end OMA.StageThreeQuadraticAnalytic

#print axioms OMA.StageThreeQuadraticAnalytic.bounded_LSeries_norm
#print axioms OMA.StageThreeQuadraticAnalytic.quadratic_circle_error
#print axioms OMA.StageThreeQuadraticAnalytic.quadratic_scaled_error
