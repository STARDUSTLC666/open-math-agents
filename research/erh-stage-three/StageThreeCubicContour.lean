import StageThreeCubicDirichlet
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Move the Dirichlet truncation error to the right before estimating the integral. -/
noncomputable section
namespace OMA.StageThreeCubicContour
open Complex Set NumberField NumberField.InfinitePlace MeasureTheory
open StageThreeGaussian StageThreeCubicDirichlet
open DedekindMellin (StripBound StripDecay completion vertical_integral_shift)
open scoped NumberField Real

variable (K : Type) [Field K] [NumberField K]

/-- All of the factors of the symmetric completion except for the Dirichlet series. -/
def arch (z : ℂ) : ℂ :=
  exp (z * (Real.log (discr K).natAbs / 2 : ℝ)) * Gammaℝ z ^ nrRealPlaces K *
    Gammaℂ z ^ nrComplexPlaces K

theorem xi_eq {z : ℂ} (hz : 1 < z.re) :
    StageThreeCompletion.xi K z = z*(z-1)*arch K z*dedekindZeta K z := by
  rw [StageThreeCompletion.agrees K hz]
  simp only [arch, completion]
  ring

private theorem gammaR_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gammaℝ z := by
  have hn (n : ℕ) : z / 2 ≠ -(n : ℂ) := by
    intro e
    have hr := congrArg Complex.re e
    simp only [div_ofNat_re, neg_re, natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold Gammaℝ
  apply DifferentiableAt.mul
  · apply DifferentiableAt.const_cpow _ (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
    fun_prop
  · exact (differentiableAt_Gamma _ hn).comp z (f := fun w : ℂ => w/2) (by fun_prop)

private theorem gammaC_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gammaℂ z := by
  have hshift : 0 < (z+1).re := by simp; linarith
  have h := (gammaR_diff hz).mul ((gammaR_diff hshift).comp z (f := fun w : ℂ => w+1) (by fun_prop))
  rw [show Gammaℂ = fun w => Gammaℝ w * Gammaℝ (w+1) from
    funext fun w => (Gammaℝ_mul_Gammaℝ_add_one w).symm]
  exact h

theorem arch_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (arch K) z := by
  unfold arch
  exact (((by fun_prop : DifferentiableAt ℂ
    (fun w : ℂ => exp (w * (Real.log (discr K).natAbs / 2 : ℝ))) z).mul
    ((gammaR_diff hz).pow _)).mul ((gammaC_diff hz).pow _))

theorem finiteZeta_diff (N : ℕ) (z : ℂ) : DifferentiableAt ℂ (finiteZeta K N) z := by
  unfold finiteZeta
  apply DifferentiableAt.fun_sum
  intro n _
  by_cases hn : n = 0
  · subst n; simp only [LSeries.term_zero]; fun_prop
  · simp only [LSeries.term_of_ne_zero hn]
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    let : NeZero (n : ℂ) := ⟨hnc⟩
    exact (differentiableAt_const (c := (DedekindMellin.coeff K n : ℂ))).div
      (differentiableAt_const_cpow_of_neZero (n : ℂ) z)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hnc))

theorem arch_bound {a b : ℝ} (ha : 0 < a) : StripBound a b (arch K) := by
  let l := Real.log (discr K).natAbs / 2
  obtain ⟨E, hE⟩ := isCompact_Icc.bddAbove_image (f := fun x : ℝ => Real.exp (x*l))
    (K := Icc a b) (by fun_prop)
  obtain ⟨R, hR0, hR⟩ := (DedekindMellin.gammaR_strip (b := b) ha).bound
  obtain ⟨C, hC0, hC⟩ := (DedekindMellin.gammaC_strip (b := b) ha).bound
  refine ⟨max E 0 * R ^ nrRealPlaces K * C ^ nrComplexPlaces K, by positivity, ?_⟩
  intro z hz
  have hexp : ‖exp (z * (l : ℂ))‖ ≤ max E 0 := by
    simpa only [norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using
      (hE (mem_image_of_mem (fun x : ℝ => Real.exp (x*l)) hz)).trans (le_max_left E 0)
  simp only [arch, norm_mul, norm_pow]
  gcongr
  · exact hR z hz
  · exact hC z hz

/-- The truncation integrand includes the Gaussian and the Cauchy denominator. -/
def remainder (N : ℕ) (s z : ℂ) : ℂ :=
  (StageThreeCompletion.xi K z - z*(z-1)*arch K z*finiteZeta K N z) * gaussian s z / (z-s)

theorem remainder_eq (N : ℕ) (s : ℂ) {z : ℂ} (hz : 1 < z.re) :
    remainder K N s z =
      (z*(z-1)*arch K z*(dedekindZeta K z-finiteZeta K N z))*gaussian s z/(z-s) := by
  rw [remainder, xi_eq K hz]
  ring

theorem shift_remainder {N : ℕ} (hN : 0 < N) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    {s : ℂ} (hs : s.re < a) :
    (∫ t : ℝ, remainder K N s (a+t*I)) = ∫ t : ℝ, remainder K N s (b+t*I) := by
  obtain ⟨A, hA0, hA⟩ := arch_bound K (zero_lt_one.trans ha) (b := b)
  let M := mass K a
  have hM : 0 ≤ M := tsum_nonneg (fun _ => norm_nonneg _)
  have hp : ∀ z : ℂ, z.re ∈ Icc a b →
      ‖StageThreeCompletion.xi K z - z*(z-1)*arch K z*finiteZeta K N z‖ ≤
        (A*M)*(1+‖z‖)^2 := by
    intro z hz
    have hZ := truncation K hN ha hz.1
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNpow : (1 : ℝ) ≤ (N : ℝ)^(z.re-a) := Real.one_le_rpow hN1 (sub_nonneg.mpr hz.1)
    have hZ' : ‖dedekindZeta K z-finiteZeta K N z‖ ≤ M := hZ.trans
      (div_le_self hM hNpow)
    rw [xi_eq K (ha.trans_le hz.1), ← mul_sub, norm_mul, norm_mul, norm_mul]
    have hz1 : ‖z-1‖ ≤ 1+‖z‖ := by simpa [add_comm] using norm_sub_le z 1
    have hprod : ‖z‖*‖z-1‖ ≤ (1+‖z‖)^2 := by
      rw [pow_two]
      exact mul_le_mul (le_add_of_nonneg_left zero_le_one) hz1 (norm_nonneg _) (by positivity)
    calc
      ‖z‖ * ‖z-1‖ * ‖arch K z‖ * ‖dedekindZeta K z-finiteZeta K N z‖ ≤
          (1+‖z‖)^2*A*M := by
        apply mul_le_mul (mul_le_mul hprod (hA z hz) (norm_nonneg _) (by positivity)) hZ'
        · positivity
        · positivity
      _ = _ := by ring
  refine vertical_integral_shift hab (fun z hz => ?_) ?_
  · have hn : z-s ≠ 0 := by
      intro he
      have hr := congrArg Complex.re (sub_eq_zero.mp he)
      linarith [hz.1]
    have hfinite := ((((by fun_prop : DifferentiableAt ℂ (fun x : ℂ => x) z).mul
      (by fun_prop : DifferentiableAt ℂ (fun x : ℂ => x-1) z)).mul
      (arch_diff K (zero_lt_one.trans (ha.trans_le hz.1)))).mul (finiteZeta_diff K N z))
    unfold remainder gaussian
    exact ((((StageThreeCompletion.entire K) z).sub hfinite).mul (by fun_prop)).div (by fun_prop) hn
  · have hid : (fun z => (StageThreeCompletion.xi K z-z*(z-1)*arch K z*finiteZeta K N z) *
        gaussian s z * (z-s)⁻¹) = remainder K N s := by
      funext z
      exact (div_eq_mul_inv _ _).symm
    have hinv : StripBound a b (fun z => (z-s)⁻¹) := by
      refine ⟨(a-s.re)⁻¹, by positivity, fun z hz => ?_⟩
      rw [norm_inv, ← one_div, ← one_div]
      apply one_div_le_one_div_of_le (sub_pos.mpr hs)
      have hh : a-s.re ≤ (z-s).re := by rw [sub_re]; linarith [hz.1]
      exact hh.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    exact hid ▸ (weighted_decay (mul_nonneg hA0 hM) hp s).mul_bound hinv

end OMA.StageThreeCubicContour

#print axioms OMA.StageThreeCubicContour.xi_eq
#print axioms OMA.StageThreeCubicContour.remainder_eq
#print axioms OMA.StageThreeCubicContour.shift_remainder
#print axioms OMA.StageThreeCubicContour.arch_diff
#print axioms OMA.StageThreeCubicContour.finiteZeta_diff
#print axioms OMA.StageThreeCubicContour.arch_bound
