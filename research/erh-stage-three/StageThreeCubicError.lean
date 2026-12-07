import StageThreeCubicContour

/-! Explicit bounds for the shifted Dirichlet remainder in the cubic contour computation. -/
noncomputable section
namespace OMA.StageThreeCubicError

open Complex MeasureTheory NumberField
open StageThreeCubicDirichlet StageThreeCubicContour StageThreeGaussian
open scoped Real

variable (K : Type) [Field K] [NumberField K]

private theorem gammaR_norm_le {z : ℂ} (hz : 0 < z.re) :
    ‖Gammaℝ z‖ ≤ ‖Gammaℝ (z.re : ℂ)‖ := by
  simp only [Gammaℝ_def, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    div_ofNat_re, neg_re, ofReal_re]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg Real.pi_pos.le _)
  rw [show (z.re : ℂ) / 2 = ((z.re / 2 : ℝ) : ℂ) by push_cast; norm_num]
  rw [Gamma_ofReal, Complex.norm_of_nonneg (Real.Gamma_pos_of_pos (half_pos hz)).le]
  simpa only [div_ofNat_re] using DedekindMellin.norm_Gamma_le_real
    (s := z / 2) (by simpa only [div_ofNat_re] using half_pos hz)

private theorem gammaC_norm_le {z : ℂ} (hz : 0 < z.re) :
    ‖Gammaℂ z‖ ≤ ‖Gammaℂ (z.re : ℂ)‖ := by
  have hp : 0 < (z + 1).re := by simp; linarith
  have h := gammaR_norm_le hp
  rw [show ((z + 1).re : ℂ) = (z.re : ℂ) + 1 by simp] at h
  simp only [← Gammaℝ_mul_Gammaℝ_add_one, norm_mul]
  exact mul_le_mul (gammaR_norm_le hz) h (norm_nonneg _) (norm_nonneg _)

/-- On a vertical line the archimedean factor is bounded by its value at height zero. -/
theorem arch_norm_le {z : ℂ} (hz : 0 < z.re) :
    ‖arch K z‖ ≤ ‖arch K (z.re : ℂ)‖ := by
  simp only [arch, norm_mul, norm_pow, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  gcongr
  · exact gammaR_norm_le hz
  · exact gammaC_norm_le hz

def line (x t : ℝ) : ℂ := (x : ℂ) + t*I

@[simp] theorem line_re (x t : ℝ) : (line x t).re = x := by simp [line]

@[simp] theorem line_im (x t : ℝ) : (line x t).im = t := by simp [line]

/-- The two Cauchy centers for the circle about 2 belong to this rectangle. -/
def Center (s : ℂ) : Prop := -2 ≤ s.re ∧ s.re ≤ 3 ∧ |s.im| ≤ 1

theorem centers_of_disk {s : ℂ} (hs : ‖s - 2‖ ≤ 1) :
    Center s ∧ Center (1 - s) := by
  have hr := (Complex.abs_re_le_norm (s - 2)).trans hs
  have hi := (Complex.abs_im_le_norm (s - 2)).trans hs
  have hr' : |s.re - 2| ≤ 1 := by simpa using hr
  have hi' : |s.im| ≤ 1 := by simpa using hi
  obtain ⟨hl, hu⟩ := abs_le.mp hr'
  constructor
  · exact ⟨by linarith, by linarith, hi'⟩
  · simp only [Center, sub_re, one_re, sub_im, one_im, zero_sub, abs_neg]
    exact ⟨by linarith, by linarith, hi'⟩

private theorem gaussian_line_bound {s : ℂ} (hs : Center s) {x : ℝ}
    (hx : 3 < x) (t : ℝ) :
    ‖gaussian s (line x t)‖ ≤
      Real.exp (((x+2)^2+1)/32) * Real.exp (-(1/64)*t^2) := by
  obtain ⟨hsl, hsu, hsi⟩ := hs
  have hxs : 0 ≤ x - s.re := by linarith
  have hx2 : 0 ≤ x + 2 := by linarith
  have hr : (x - s.re)^2 ≤ (x + 2)^2 :=
    (sq_le_sq₀ hxs hx2).2 (by linarith)
  have hi : s.im^2 ≤ (1 : ℝ)^2 := sq_le_sq.mpr (by simpa using hsi)
  rw [norm_gaussian, line_re, line_im, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (t - 2*s.im)]

private theorem polynomial_on_line {x : ℝ} (hx : 3 < x) (t : ℝ) :
    ‖line x t‖ * ‖line x t - 1‖ ≤ x^2 + t^2 := by
  have hz : ‖line x t‖^2 = x^2 + t^2 := by
    rw [Complex.sq_norm, normSq_apply, line_re, line_im]
    ring
  have hw : ‖line x t - 1‖^2 = (x-1)^2 + t^2 := by
    rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, line_re, line_im, one_re, one_im, sub_zero]
    ring
  have hp : ‖line x t - 1‖ ≤ ‖line x t‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [hw, hz]
    nlinarith
  calc
    ‖line x t‖ * ‖line x t - 1‖ ≤ ‖line x t‖ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = x^2 + t^2 := hz

def rightIntegrand (F : ℂ → ℂ) (s z : ℂ) : ℂ :=
  z*(z-1)*arch K z*F z*gaussian s z/(z-s)

def lineScale (x : ℝ) : ℝ :=
  ‖arch K (x : ℂ)‖ * Real.exp (((x+2)^2+1)/32) / (x-3)

theorem norm_rightIntegrand {F : ℂ → ℂ} {s : ℂ} (hs : Center s) {x : ℝ}
    (hx : 3 < x) {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (hF : ‖F (line x t)‖ ≤ M) :
    ‖rightIntegrand K F s (line x t)‖ ≤
      lineScale K x * M * ((x^2+t^2) * Real.exp (-(1/64)*t^2)) := by
  have harch := arch_norm_le K (z := line x t) (by rw [line_re]; linarith)
  rw [line_re] at harch
  have hd : x-3 ≤ ‖line x t - s‖ := by
    calc
      x-3 ≤ (line x t - s).re := by rw [sub_re, line_re]; linarith [hs.2.1]
      _ ≤ |(line x t - s).re| := le_abs_self _
      _ ≤ _ := Complex.abs_re_le_norm _
  simp only [rightIntegrand, norm_div, norm_mul]
  calc
    _ ≤ (‖line x t‖ * ‖line x t - 1‖ * ‖arch K (line x t)‖ * ‖F (line x t)‖ *
        ‖gaussian s (line x t)‖) / (x-3) :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hx) hd
    _ ≤ ((x^2+t^2) * ‖arch K (x : ℂ)‖ * M *
        (Real.exp (((x+2)^2+1)/32) * Real.exp (-(1/64)*t^2))) / (x-3) := by
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hx.le)
      gcongr
      · exact polynomial_on_line hx t
      · exact gaussian_line_bound hs hx t
    _ = _ := by unfold lineScale; ring

theorem quadratic_gaussian_le (x t : ℝ) :
    (x^2+t^2) * Real.exp (-(1/64)*t^2) ≤ (x^2+128) * Real.exp (-(1/128)*t^2) := by
  let y : ℝ := t^2/128
  have h0 : 0 ≤ y := by dsimp [y]; positivity
  have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)
  have hy : y * Real.exp (-y) ≤ 1 := by
    calc
      _ ≤ Real.exp y * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp y]) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have ht : t^2 = 128*y := by dsimp [y]; ring
  have e1 : -(1/128 : ℝ)*t^2 = -y := by dsimp [y]; ring
  have e2 : -(1/64 : ℝ)*t^2 = -y + -y := by dsimp [y]; ring
  rw [e1, e2, Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  rw [add_mul, ht, mul_assoc]
  exact add_le_add (mul_le_of_le_one_right (sq_nonneg x) h1)
    (by simpa using mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 128))

/-- A Gaussian majorant with a closed form for its integral. -/
def lineMass (x : ℝ) : ℝ :=
  lineScale K x * (x^2+128) * Real.sqrt (Real.pi / (1/128))

theorem integral_norm_rightIntegrand {F : ℂ → ℂ} {s : ℂ} (hs : Center s) {x : ℝ}
    (hx : 3 < x) {M : ℝ} (hM : 0 ≤ M) (hF : ∀ t, ‖F (line x t)‖ ≤ M) :
    (∫ t : ℝ, ‖rightIntegrand K F s (line x t)‖) ≤ lineMass K x * M := by
  let A := lineScale K x * M
  have hA : 0 ≤ A := by dsimp [A, lineScale]; positivity
  let G : ℝ → ℝ := fun t => (A*(x^2+128)) * Real.exp (-(1/128)*t^2)
  have hG : Integrable G := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/128)).const_mul _
  calc
    _ ≤ ∫ t : ℝ, G t := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hG
      refine Filter.Eventually.of_forall fun t => (norm_rightIntegrand K hs hx hM (hF t)).trans ?_
      change A * ((x^2+t^2) * Real.exp (-(1/64)*t^2)) ≤ G t
      simpa only [G, mul_assoc] using mul_le_mul_of_nonneg_left (quadratic_gaussian_le x t) hA
    _ = _ := by
      simp only [G, integral_const_mul, integral_gaussian, A, lineMass]
      ring

theorem norm_rightIntegral {F : ℂ → ℂ} {s : ℂ} (hs : Center s) {x : ℝ}
    (hx : 3 < x) {M : ℝ} (hM : 0 ≤ M) (hF : ∀ t, ‖F (line x t)‖ ≤ M) :
    ‖∫ t : ℝ, rightIntegrand K F s (line x t)‖ ≤ lineMass K x * M :=
  (norm_integral_le_integral_norm _).trans (integral_norm_rightIntegrand K hs hx hM hF)

/-- Move the error to real part 44 and integrate the explicit pointwise majorant. -/
theorem shifted_error {s : ℂ} (hs : Center s) :
    ‖∫ t : ℝ, remainder K 8192 s (line 10 t)‖ ≤
      lineMass K 44 * (mass K 2 / (8192 : ℝ)^42) := by
  have hshift : (∫ t : ℝ, remainder K 8192 s (line 10 t)) =
      ∫ t : ℝ, remainder K 8192 s (line 44 t) :=
    shift_remainder K (N := 8192) (by decide) (by norm_num) (by norm_num) (by linarith [hs.2.1])
  rw [hshift]
  let F := fun z => dedekindZeta K z - finiteZeta K 8192 z
  have he : (fun t : ℝ => remainder K 8192 s (line 44 t)) =
      fun t : ℝ => rightIntegrand K F s (line 44 t) := by
    funext t
    exact remainder_eq K 8192 s (by rw [line_re]; norm_num)
  rw [he]
  exact norm_rightIntegral K hs (by norm_num)
    (div_nonneg (tsum_nonneg fun _ => norm_nonneg _) (by positivity))
    (fun t => truncation_8192 K (line_re 44 t))

/-- Uniform bound on the combined error for the two centers on the Cauchy circle. -/
theorem shifted_error_on_disk {s : ℂ} (hs : ‖s - 2‖ ≤ 1) :
    ‖(∫ t : ℝ, remainder K 8192 s (line 10 t)) +
      (∫ t : ℝ, remainder K 8192 (1-s) (line 10 t))‖ ≤
      2 * (lineMass K 44 * (mass K 2 / (8192 : ℝ)^42)) := by
  have hc := centers_of_disk hs
  exact (norm_add_le _ _).trans
    (by simpa only [two_mul] using add_le_add (shifted_error K hc.1) (shifted_error K hc.2))

end OMA.StageThreeCubicError

#print axioms OMA.StageThreeCubicError.arch_norm_le
#print axioms OMA.StageThreeCubicError.centers_of_disk
#print axioms OMA.StageThreeCubicError.norm_rightIntegrand
#print axioms OMA.StageThreeCubicError.quadratic_gaussian_le
#print axioms OMA.StageThreeCubicError.integral_norm_rightIntegrand
#print axioms OMA.StageThreeCubicError.norm_rightIntegral
#print axioms OMA.StageThreeCubicError.shifted_error
#print axioms OMA.StageThreeCubicError.shifted_error_on_disk
