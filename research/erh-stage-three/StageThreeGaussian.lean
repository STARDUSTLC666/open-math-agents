import StageThreeCompletion

/-! Uniform strip decay after Gaussian damping, and contour shifts without a crossed pole. -/
noncomputable section
namespace OMA.StageThreeGaussian
open Complex Set MeasureTheory NumberField
open DedekindMellin (StripBound StripDecay vertical_integral_shift)

def gaussian (s z : ℂ) : ℂ := Complex.exp ((z-s)^2/32)

theorem norm_gaussian (s z : ℂ) :
    ‖gaussian s z‖ = Real.exp (((z.re-s.re)^2-(z.im-s.im)^2)/32) := by
  rw [gaussian, Complex.norm_exp]
  change Real.exp ((((z-s)^2)/((32:ℝ):ℂ)).re) = _
  rw [Complex.div_ofReal_re, pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  ring_nf

private theorem gaussian_bound {a b : ℝ} (s z : ℂ) (hz : z.re ∈ Icc a b) :
    ‖gaussian s z‖ ≤ Real.exp (((|a|+|b|+|s.re|)^2+s.im^2)/32) * Real.exp (-z.im^2/64) := by
  have hσ : |z.re| ≤ |a|+|b| := by
    apply abs_le.mpr
    constructor <;> linarith [hz.1, hz.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  have hsr : |z.re-s.re| ≤ |a|+|b|+|s.re| := (abs_sub _ _).trans (add_le_add hσ le_rfl)
  have hsr2 := pow_le_pow_left₀ (abs_nonneg (z.re-s.re)) hsr 2
  rw [sq_abs] at hsr2
  rw [norm_gaussian, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hsr2, sq_nonneg (z.im-2*s.im)]

private theorem exp_absorbs (x : ℝ) (hx : 0 ≤ x) :
    (1+x)^2 ≤ 5*Real.exp x := by
  have h₀ : 1 ≤ Real.exp x := by simpa using Real.exp_le_exp.mpr hx
  have h₁ := Real.pow_div_factorial_le_exp x hx 1
  have h₂ := Real.pow_div_factorial_le_exp x hx 2
  norm_num at h₁ h₂
  linarith only [h₀,h₁,h₂, show (1+x)^2 = 1+2*x+x^2 by ring]

theorem weighted_decay {F : ℂ → ℂ} {a b C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ z : ℂ, z.re ∈ Icc a b → ‖F z‖ ≤ C*(1+‖z‖)^2) (s : ℂ) :
    StripDecay a b (fun z => F z * gaussian s z) := by
  let A := (|a|+|b|+|s.re|)^2/32+s.im^2/32
  let D := 1+|a|+|b|
  let B := 2*(D^2+1)
  refine ⟨C*(B*(64^2*5))*Real.exp A, by dsimp [B]; positivity, ?_⟩
  intro z hz
  let u := z.im^2/64
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hσ : |z.re| ≤ |a|+|b| := by
    apply abs_le.mpr
    constructor <;> linarith [hz.1, hz.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  have hn : 1+‖z‖ ≤ D + |z.im| := by
    dsimp [D]
    linarith only [Complex.norm_le_abs_re_add_abs_im z, hσ]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs : (1+‖z‖)^2 ≤ B*(1+z.im^2) := by
    refine (pow_le_pow_left₀ (by positivity) hn 2).trans ?_
    have hq := sq_nonneg (D-|z.im|)
    have habs : |z.im|^2 = z.im^2 := sq_abs _
    have hw := mul_nonneg (sq_nonneg D) (sq_nonneg z.im)
    dsimp [B]
    nlinarith only [hq,habs,hw,sq_nonneg z.im]
  have hW : (1+z.im^2)^2 ≤ 64^2*(1+u)^2 := by
    have hh : 1+z.im^2 ≤ 64*(1+u) := by dsimp [u]; linarith
    refine (pow_le_pow_left₀ (by positivity) hh 2).trans_eq ?_
    rw [mul_pow]
  have hnorm : (1+z.im^2)*‖F z‖ ≤ C*(B*(1+z.im^2)^2) := by
    calc
      _ ≤ (1+z.im^2)*(C*(1+‖z‖)^2) := mul_le_mul_of_nonneg_left (hF z hz) (by positivity)
      _ ≤ (1+z.im^2)*(C*(B*(1+z.im^2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hC) (by positivity)
      _ = _ := by ring
  have hpoly : (1+z.im^2)*‖F z‖ ≤ C*(B*(64^2*5))*Real.exp u := by
    refine hnorm.trans ?_
    calc
      _ ≤ C*(B*(64^2*(1+u)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hB) hC
      _ ≤ C*(B*(64^2*(5*Real.exp u))) := by
        gcongr
        exact exp_absorbs u hu
      _ = _ := by ring
  have hg : ‖gaussian s z‖ ≤ Real.exp A * Real.exp (-u) := by
    have hA : A = ((|a|+|b|+|s.re|)^2+s.im^2)/32 := by dsimp [A]; ring
    rw [hA, show -u = -z.im^2/64 by dsimp [u]; ring]
    exact gaussian_bound s z hz
  rw [norm_mul, ← mul_assoc]
  refine (mul_le_mul hpoly hg (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show C*(B*(64^2*5))*Real.exp u*(Real.exp A*Real.exp (-u)) =
    C*(B*(64^2*5))*Real.exp A*(Real.exp u*Real.exp (-u)) by ring,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private theorem inverse_bound {a b : ℝ} {s : ℂ} (h : s.re < a ∨ b < s.re) :
    StripBound a b (fun z => (z-s)⁻¹) := by
  have gap : ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, z.re ∈ Icc a b → d ≤ |(z-s).re| := by
    rcases h with hl | hr
    · refine ⟨a-s.re, sub_pos.mpr hl, fun z hz => ?_⟩
      rw [sub_re]
      exact (sub_le_sub_right hz.1 s.re).trans (le_abs_self _)
    · refine ⟨s.re-b, sub_pos.mpr hr, fun z hz => ?_⟩
      rw [sub_re]
      linarith [hz.2, neg_abs_le (z.re-s.re)]
  obtain ⟨d, hd, hdz⟩ := gap
  refine ⟨d⁻¹, by positivity, fun z hz => ?_⟩
  rw [norm_inv, ← one_div, ← one_div]
  exact one_div_le_one_div_of_le hd ((hdz z hz).trans (Complex.abs_re_le_norm _))

variable (K : Type) [Field K] [NumberField K]

def integrand (s z : ℂ) : ℂ := StageThreeCompletion.xi K z * gaussian s z / (z-s)

theorem shift_without_pole {a b : ℝ} (hab : a ≤ b) {s : ℂ} (hs : s.re < a ∨ b < s.re) :
    (∫ t : ℝ, integrand K s (a+t*I)) = ∫ t : ℝ, integrand K s (b+t*I) := by
  obtain ⟨C, hC, hxi⟩ := StageThreeCompletion.strip_bound K a b
  refine vertical_integral_shift hab (fun z hz => ?_) ?_
  · have hn : z-s ≠ 0 := by
      intro e
      have h := congrArg Complex.re (sub_eq_zero.mp e)
      rcases hs with hl | hr <;> linarith [hz.1,hz.2]
    unfold integrand gaussian
    exact (((StageThreeCompletion.entire K) z).mul (by fun_prop)).div (by fun_prop) hn
  · have he : (fun z => StageThreeCompletion.xi K z * gaussian s z * (z-s)⁻¹) = integrand K s := by
      funext z
      exact (div_eq_mul_inv _ _).symm
    exact he ▸ (weighted_decay hC hxi s).mul_bound (inverse_bound hs)

end OMA.StageThreeGaussian

#print axioms OMA.StageThreeGaussian.norm_gaussian
#print axioms OMA.StageThreeGaussian.weighted_decay
#print axioms OMA.StageThreeGaussian.shift_without_pole
