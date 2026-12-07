import StageThreeHurwitz
import StageThreeCauchy
import StageThreeInverse

/-! A uniform complex error for the rational Cayley germ, including its first 27 coefficients. -/
noncomputable section
namespace OMA.StageThreeRationalAnalytic
open Complex NumberField Metric Set
open scoped Topology

open StageThreeHurwitz

def approximation (a : ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range N, value s (a+n)) + endpoint s (a+N)

private theorem product_bound {s : ℂ} (hs : ‖s‖ ≤ 4) (k : ℕ) :
    ‖signedProduct s k‖ ≤ ∏ j ∈ Finset.range k, (4+(j:ℝ)) := by
  induction k with
  | zero => simp [signedProduct]
  | succ k ih =>
    rw [signedProduct, norm_mul, Finset.prod_range_succ]
    apply mul_le_mul ih _ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
    calc
      _ ≤ ‖-s‖ + ‖(k:ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_neg, Complex.norm_natCast]; gcongr

theorem approximation_error_small {s : ℂ} (hRe : 1 < s.re) (hn : ‖s‖ ≤ 4)
    {a : ℝ} (ha : 0 < a) (N : ℕ) (hN : 1 ≤ a+N) :
    ‖(∑' n : ℕ, value s (a+n)) - approximation a N s‖ ≤
      1 / (3*(a+N)^6) := by
  let x : ℝ := a+N
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hN
  have hrpow : x ^ (-s.re-5) ≤ (x^6)⁻¹ := by
    calc
      _ ≤ x ^ (-(6:ℝ)) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = _ := by rw [Real.rpow_neg hx.le, ← Real.rpow_natCast]; rfl
  have hshape : remainderShape s x ≤ 1/(6*x^6) := by
    unfold remainderShape
    calc
      _ ≤ (x^6)⁻¹/(s.re+5) := div_le_div_of_nonneg_right hrpow (by linarith)
      _ ≤ (x^6)⁻¹/6 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = _ := by ring
  have hprod := product_bound hn 6
  norm_num [Finset.prod_range_succ] at hprod
  calc
    _ ≤ (‖signedProduct s 6‖ / 30240) * remainderShape s x := approximation_error hRe ha N
    _ ≤ 2 * (1/(6*x^6)) := by
      apply mul_le_mul (by linarith) hshape
      · unfold remainderShape
        exact div_nonneg (Real.rpow_nonneg hx.le _) (by linarith)
      · norm_num
    _ = _ := by change _ = 1/(3*x^6); ring

private theorem pow_analytic {a : ℝ} (ha : 0 < a) {s : ℂ} :
    AnalyticAt ℂ (fun t => (a:ℂ)^t) s := by
  simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')]
  fun_prop

theorem approximation_analytic {a : ℝ} (ha : 0 < a) (N : ℕ) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (approximation a N) s := by
  have hp (k : ℕ) : AnalyticAt ℂ (fun t => signedProduct t k) s := by
    induction k with
    | zero => exact analyticAt_const
    | succ k ih =>
      exact ih.mul (by fun_prop : AnalyticAt ℂ (fun t : ℂ => -t - (k:ℂ)) s)
  have hpd (k : ℕ) : AnalyticAt ℂ (fun t => powerDeriv t k (a+N)) s :=
    (hp k).mul ((pow_analytic (by positivity)).comp (by fun_prop))
  have hv (n : ℕ) : AnalyticAt ℂ (fun t => value t (a+n)) s :=
    (pow_analytic (by positivity)).comp (by fun_prop)
  have h1 : (1:ℂ)-s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hprim : AnalyticAt ℂ (fun t => primitive t (a+N)) s := by
    unfold primitive
    exact ((pow_analytic (by positivity)).comp (by fun_prop)).div (by fun_prop) h1
  unfold approximation endpoint
  refine (Finset.analyticAt_fun_sum _ fun n _ => hv n).add ?_
  exact (hprim.neg.add (hv N).div_const).sub (hpd 1).div_const |>.add
    (hpd 3).div_const |>.sub (hpd 5).div_const

open GridConjugation (coord)

theorem cayley_bounds {w : ℂ} (hw : ‖w‖ ≤ 3/8) :
    w ≠ 1 ∧ 13/11 ≤ (coord w).re ∧ ‖coord w‖ ≤ 4 := by
  have hw1 : w ≠ 1 := by
    intro h
    rw [h, norm_one] at hw
    norm_num at hw
  have hnorm : ‖(1:ℂ)-w‖ ≤ 11/8 := by
    calc
      _ ≤ ‖(1:ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_one]; linarith
  have hlow : 5/8 ≤ ‖(1:ℂ)-w‖ := by
    have ht := norm_sub_norm_le (1:ℂ) w
    rw [norm_one] at ht
    linarith
  have hW : normSq w ≤ (3/8:ℝ)^2 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hw _
  have hD : normSq ((1:ℂ)-w) ≤ (11/8:ℝ)^2 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm _
  have hd : 0 < normSq ((1:ℂ)-w) := normSq_pos.mpr (sub_ne_zero.mpr hw1.symm)
  have hidentity : (coord w).re * normSq ((1:ℂ)-w) * 2 =
      normSq ((1:ℂ)-w) + 3*(1-normSq w) := by
    unfold coord
    rw [Complex.div_re]
    field_simp [hd.ne']
    norm_num [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, normSq_apply]
    ring
  refine ⟨hw1, (le_of_mul_le_mul_right ?_ hd), ?_⟩
  · nlinarith only [hidentity,hW,hD]
  · rw [coord, norm_div, div_le_iff₀ (by linarith)]
    have ht := norm_add_le (2:ℂ) w
    norm_num at ht
    linarith

theorem rational_series {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta ℚ s = ∑' n : ℕ, value s (1+n) := by
  rw [StageTwoMoment.rat_series, LSeries]
  have h := LSeriesSummable_one_iff.mpr hs
  rw [h.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero (by omega : n+1 ≠ 0)]
  simp only [Pi.one_apply, value, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_natCast, Nat.cast_succ, cpow_neg, one_div]
  rw [add_comm (1:ℂ)]

private def factor (w : ℂ) : ℂ := (1-w)^6 * (coord w - 1)

def rationalApprox (w : ℂ) : ℂ := factor w * approximation 1 512 (coord w)

private theorem germ_eq (w : ℂ) : GridConjugation.arithmeticGerm ℚ w =
    factor w * dedekindZeta ℚ (coord w) := by
  simp only [GridConjugation.arithmeticGerm, Module.finrank_self, factor, mul_assoc]

theorem zeta_analytic {s : ℂ} (hs : 1 < s.re) : AnalyticAt ℂ (dedekindZeta ℚ) s := by
  rw [StageTwoMoment.rat_series]
  have hab : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) ≤ ((1:ℝ):EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun _ h => LSeriesSummable_one_iff.mpr (by simpa using h))
  exact LSeries_analyticOnNhd _ _ (hab.trans_lt (EReal.coe_lt_coe_iff.mpr hs))

private theorem both_analytic {w : ℂ} (hw : ‖w‖ ≤ 3/8) :
    AnalyticAt ℂ (GridConjugation.arithmeticGerm ℚ) w ∧ AnalyticAt ℂ rationalApprox w := by
  obtain ⟨hn, hr, _⟩ := cayley_bounds hw
  have hcoord : AnalyticAt ℂ coord w := by
    unfold coord
    fun_prop (disch := exact sub_ne_zero.mpr hn.symm)
  have hf : AnalyticAt ℂ factor w := by
    unfold factor
    exact (by fun_prop : AnalyticAt ℂ (fun x : ℂ => (1-x)^6) w).mul (hcoord.sub analyticAt_const)
  have hre : 1 < (coord w).re := lt_of_lt_of_le (by norm_num) hr
  have hne : coord w ≠ 1 := by
    intro h
    rw [h, one_re] at hre
    exact (lt_irrefl _ hre)
  refine ⟨?_, hf.mul ((approximation_analytic (by norm_num) 512 hne).comp hcoord)⟩
  have he : GridConjugation.arithmeticGerm ℚ =
      fun u => factor u * dedekindZeta ℚ (coord u) := funext germ_eq
  rw [he]
  exact hf.mul ((zeta_analytic hre).comp hcoord)

theorem rational_circle_error {w : ℂ} (hw : ‖w‖ ≤ 3/8) :
    ‖GridConjugation.arithmeticGerm ℚ w - rationalApprox w‖ ≤ 1/2^50 := by
  obtain ⟨_, hr, hn⟩ := cayley_bounds hw
  have hre : 1 < (coord w).re := lt_of_lt_of_le (by norm_num) hr
  have happ := approximation_error_small hre hn (by norm_num : (0:ℝ) < 1) 512 (by norm_num)
  have hf : ‖factor w‖ ≤ 40 := by
    unfold factor
    rw [norm_mul, norm_pow]
    have h₁ : ‖(1:ℂ)-w‖ ≤ 11/8 := by
      simpa only [norm_one] using (norm_sub_le (1:ℂ) w).trans (by rw [norm_one]; linarith)
    have h₂ : ‖coord w - 1‖ ≤ 5 := by
      simpa only [norm_one] using (norm_sub_le (coord w) 1).trans (by rw [norm_one]; linarith)
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₁ 6) h₂ (norm_nonneg _) (by positivity)).trans ?_
    norm_num
  rw [germ_eq, rationalApprox, ← mul_sub, norm_mul]
  rw [← rational_series hre] at happ
  exact (mul_le_mul hf happ (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- Transfer a circle error to the coefficients with the normalization of the finite-stage test. -/
theorem scaled_error_of_circle {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ} {error bound : ℝ}
    {j : ℕ}
    (ha : ∀ w : ℂ, ‖w‖ ≤ 3/8 → AnalyticAt ℂ (GridConjugation.arithmeticGerm K) w ∧ AnalyticAt ℂ g w)
    (he : ∀ w : ℂ, ‖w‖ ≤ 3/8 → ‖GridConjugation.arithmeticGerm K w - g w‖ ≤ error)
    (hb : error * (2:ℝ)^j ≤ bound) :
    ‖StageThreeInverse.scaled K j -
      (((3/4:ℝ)^j : ℝ):ℂ) * StageThreeCauchy.coeff g 0 j‖ ≤ bound := by
  have hr : 0 < (3/8:ℝ) := by norm_num
  have diff : DiffContOnCl ℂ (GridConjugation.arithmeticGerm K - g) (ball 0 (3/8)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    have he : ‖w‖ ≤ 3/8 := by simpa [mem_closedBall, dist_zero_right] using hw
    exact ((ha w he).1.sub (ha w he).2).differentiableAt.differentiableWithinAt
  have h₀ := ha 0 (by norm_num)
  have hc := StageThreeCauchy.coeff_error hr h₀.1 h₀.2 diff
    (fun w hw => he w (by simp only [mem_sphere, dist_zero_right] at hw; exact hw.le)) j
  change ‖(((3/4:ℝ)^j : ℝ):ℂ) *
    (StageThreeCauchy.coeff (GridConjugation.arithmeticGerm K) 0 j) -
    (((3/4:ℝ)^j : ℝ):ℂ) * StageThreeCauchy.coeff g 0 j‖ ≤ _
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (3/4:ℝ)^j)).trans ?_
  have hp : (3/4:ℝ)^j / (3/8:ℝ)^j = (2:ℝ)^j := by rw [← div_pow]; norm_num
  calc
    _ = error * (2:ℝ)^j := by rw [← hp]; ring
    _ ≤ _ := hb

/-- The error bound uses the exact radius-three-quarters normalization of the stage. -/
theorem rational_scaled_error (j : ℕ) (hj : j < 27) :
    ‖StageThreeInverse.scaled ℚ j -
      (((3/4:ℝ)^j : ℝ):ℂ) * StageThreeCauchy.coeff rationalApprox 0 j‖ ≤ 1/2^24 := by
  apply scaled_error_of_circle (error := 1/2^50)
  · exact fun w hw => both_analytic hw
  · exact fun w hw => rational_circle_error hw
  · have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show j ≤ 26 by omega)
    linarith only [h]

end OMA.StageThreeRationalAnalytic

#print axioms OMA.StageThreeRationalAnalytic.approximation_error_small
#print axioms OMA.StageThreeRationalAnalytic.cayley_bounds
#print axioms OMA.StageThreeRationalAnalytic.scaled_error_of_circle
#print axioms OMA.StageThreeRationalAnalytic.rational_scaled_error
