import StageThreeGaussian
import Mathlib.Analysis.Complex.RemovableSingularity

/-! A vertical contour shift across a simple pole, using a paired rational reference. -/
noncomputable section
namespace OMA.StageThreeCauchyPole

open Complex Set MeasureTheory
open DedekindMellin (StripDecay vertical_integral_shift)

private def reference (s c z : ℂ) : ℂ := (z-s)⁻¹ - (z-c)⁻¹

private theorem line_re (a t : ℝ) : ((a:ℂ)+t*I).re = a := by simp
private theorem line_im (a t : ℝ) : ((a:ℂ)+t*I).im = t := by simp

private theorem inv_tail {s z : ℂ} (h : 1 ≤ |z.im-s.im|) : ‖(z-s)⁻¹‖ ≤ 1 := by
  have h' := h.trans (abs_im_le_norm (z-s))
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ h'

private theorem reference_tail {s c z : ℂ} (hc : c.im = s.im) (hz : 1 ≤ |z.im-s.im|) :
    (1+z.im^2)*‖reference s c z‖ ≤ (3+2*s.im^2)*‖s-c‖ := by
  have hs := abs_im_le_norm (z-s)
  have ht := abs_im_le_norm (z-c)
  rw [sub_im] at hs
  rw [sub_im, hc] at ht
  have hs' : z-s ≠ 0 := by intro h; rw [h, norm_zero] at hs; linarith
  have ht' : z-c ≠ 0 := by intro h; rw [h, norm_zero] at ht; linarith
  have hre : reference s c z = (s-c)/((z-s)*(z-c)) := by
    unfold reference
    field_simp [hs', ht']
    ring
  have hsq : (z.im-s.im)^2 ≤ ‖z-s‖ * ‖z-c‖ := by
    rw [← sq_abs, pow_two]
    exact mul_le_mul hs ht (abs_nonneg _) (norm_nonneg _)
  have hp : 1+z.im^2 ≤ (3+2*s.im^2)*(z.im-s.im)^2 := by
    have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hz 2
    rw [sq_abs, one_pow] at hl
    have ex := mul_nonneg (sq_nonneg s.im) (sub_nonneg.mpr hl)
    nlinarith only [hl, ex, sq_nonneg (z.im-2*s.im)]
  rw [hre, norm_div, norm_mul, ← mul_div_assoc]
  apply (div_le_iff₀ (mul_pos (norm_pos_iff.mpr hs') (norm_pos_iff.mpr ht'))).2
  calc
    _ ≤ ((3+2*s.im^2)*(z.im-s.im)^2)*‖s-c‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ ≤ ((3+2*s.im^2)*(‖z-s‖*‖z-c‖))*‖s-c‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (norm_nonneg _)
    _ = _ := by ring

private theorem strip_decay_of_tail {F : ℂ → ℂ} {a b u C : ℝ}
    (hF : ContinuousOn F {z : ℂ | z.re ∈ Icc a b})
    (hT : ∀ z : ℂ, z.re ∈ Icc a b → 1 ≤ |z.im-u| → (1+z.im^2)*‖F z‖ ≤ C) :
    StripDecay a b F := by
  let S : Set ℂ := {z : ℂ | z.re ∈ Icc a b ∧ z.im ∈ Icc (u-1) (u+1)}
  have hc : IsCompact S := by
    change IsCompact (Complex.equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc (u-1) (u+1)))
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  let g := fun z : ℂ => (1+z.im^2)*‖F z‖
  have hg : ContinuousOn g S :=
    (by fun_prop : ContinuousOn (fun z : ℂ => 1+z.im^2) S).mul (hF.mono fun _ hz => hz.1).norm
  obtain ⟨D,hD⟩ := hc.bddAbove_image hg
  refine ⟨max (max D C) 0, le_max_right _ _, fun z hz => ?_⟩
  by_cases ht : 1 ≤ |z.im-u|
  · exact (hT z hz ht).trans ((le_max_right _ _).trans (le_max_left _ _))
  · have hi : z.im ∈ Icc (u-1) (u+1) := by
      have ha := abs_lt.mp (lt_of_not_ge ht)
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    exact (hD (mem_image_of_mem g (show z ∈ S from ⟨hz,hi⟩))).trans
      ((le_max_left _ _).trans (le_max_left _ _))

private theorem reference_decay {s c : ℂ} {a b : ℝ} (hi : c.im = s.im)
    (hs : s.re ∉ Icc a b) (hc : c.re ∉ Icc a b) :
    StripDecay a b (reference s c) := by
  refine strip_decay_of_tail ?_ (fun z _ hz => reference_tail hi hz)
  intro z hz
  have hs' : z-s ≠ 0 := by
    intro he
    exact hs (sub_eq_zero.mp he ▸ hz)
  have hc' : z-c ≠ 0 := by
    intro he
    exact hc (sub_eq_zero.mp he ▸ hz)
  unfold reference
  exact (((continuousAt_id.sub continuousAt_const).inv₀ hs').sub
    ((continuousAt_id.sub continuousAt_const).inv₀ hc')).continuousWithinAt

private theorem real_kernel (x : ℝ) (hx : x ≠ 0) :
    (Integrable fun t : ℝ => x/(x^2+t^2)) ∧
      (∫ t : ℝ, x/(x^2+t^2)) = (x/|x|)*Real.pi := by
  have he (t : ℝ) : x/(x^2+t^2) = (x/x^2)*(1+(t*x⁻¹)^2)⁻¹ := by
    have ht : x^2+t^2 ≠ 0 := by positivity
    have ht' : 1+(t*x⁻¹)^2 ≠ 0 := by positivity
    field_simp [hx, ht, ht']
  simp_rw [he]
  constructor
  · exact (integrable_inv_one_add_sq.comp_mul_right' (inv_ne_zero hx)).const_mul _
  · have hi : (∫ t : ℝ, (1+(t*x⁻¹)^2)⁻¹) = |x| * Real.pi := by
      calc
        _ = |(x⁻¹)⁻¹| • (∫ t : ℝ, (1+t^2)⁻¹) :=
          MeasureTheory.Measure.integral_comp_mul_right (fun t : ℝ => (1+t^2)⁻¹) x⁻¹
        _ = _ := by
          change |(x⁻¹)⁻¹| * (∫ t : ℝ, (1+t^2)⁻¹) = _
          rw [inv_inv, integral_univ_inv_one_add_sq]
    rw [integral_const_mul, hi, ← sq_abs x]
    field_simp [abs_ne_zero.mpr hx]

private def lineRef (x y t : ℝ) : ℂ := ((x:ℂ)+t*I)⁻¹ - ((y:ℂ)+t*I)⁻¹

private theorem lineRef_re (x y t : ℝ) :
    (lineRef x y t).re = x/(x^2+t^2) - y/(y^2+t^2) := by
  simp only [lineRef, sub_re, inv_re, normSq_apply, line_re, line_im, pow_two]

private theorem lineRef_im_neg (x y t : ℝ) :
    (lineRef x y (-t)).im = -(lineRef x y t).im := by
  simp only [lineRef, sub_im, inv_im, normSq_apply, line_re, line_im, neg_mul_neg, neg_neg, neg_div]
  ring

private theorem reference_integral {s c : ℂ} {a : ℝ} (hi : c.im = s.im)
    (hs : a ≠ s.re) (hc : a ≠ c.re) :
    (∫ t : ℝ, reference s c (a+t*I)) =
      (((a-s.re)/|a-s.re|-(a-c.re)/|a-c.re|)*Real.pi : ℝ) := by
  let x := a-s.re
  let y := a-c.re
  have hx : x ≠ 0 := sub_ne_zero.mpr hs
  have hy : y ≠ 0 := sub_ne_zero.mpr hc
  have hf (t : ℝ) : reference s c (a+t*I) = lineRef x y (t + -s.im) := by
    have hl (w : ℂ) (hw : w.im = s.im) :
        (a:ℂ)+t*I-w = ((a-w.re:ℝ):ℂ)+(t + -s.im : ℝ)*I := by
      apply Complex.ext <;> simp [hw, sub_eq_add_neg]
    rw [reference, lineRef, hl s rfl, hl c hi]
  simp_rw [hf]
  rw [integral_add_right_eq_self]
  have hI : Integrable (lineRef x y) := by
    let p : ℂ := ⟨-x, 0⟩
    let q : ℂ := ⟨-y, 0⟩
    have hd : StripDecay 0 0 (reference p q) := reference_decay rfl
      (by simp [p, hx]) (by simp [q, hy])
    have he : (fun t : ℝ => reference p q ((0:ℝ)+t*I)) = lineRef x y := by
      funext t
      have el (v t : ℝ) : (0:ℂ)+t*I-(⟨-v,0⟩:ℂ) = (v:ℂ)+t*I := by
        apply Complex.ext <;> simp
      simp only [reference, lineRef, ofReal_zero, p, q, el]
    rw [← he]
    apply hd.vertical ⟨le_rfl, le_rfl⟩
    have hp (t : ℝ) : ((0:ℂ)+t*I)-p ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp [p,hx] at h'
    have hq (t : ℝ) : ((0:ℂ)+t*I)-q ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp [q,hy] at h'
    dsimp [reference]
    fun_prop (disch := first | apply hp | apply hq)
  apply Complex.ext
  · rw [← show (∫ t, (lineRef x y t).re) = (∫ t, lineRef x y t).re from integral_re hI, ofReal_re]
    simp_rw [lineRef_re]
    rw [integral_sub (real_kernel x hx).1 (real_kernel y hy).1,
      (real_kernel x hx).2, (real_kernel y hy).2]
    change _ = (x/|x|-y/|y|)*Real.pi
    ring
  · rw [← show (∫ t, (lineRef x y t).im) = (∫ t, lineRef x y t).im from integral_im hI, ofReal_im]
    have h := MeasureTheory.Measure.integral_comp_mul_right (fun t : ℝ => (lineRef x y t).im) (-1)
    norm_num [lineRef_im_neg, integral_neg] at h
    linarith

/-- The vertical integrals are parametrized by height, so the jump is (2π) times the residue. -/
theorem shift_across {F : ℂ → ℂ} {a b : ℝ} {s : ℂ}
    (ha : a < s.re) (hb : s.re < b) (hF : Differentiable ℂ F) (hD : StripDecay a b F) :
    (∫ t : ℝ, F (b+t*I)/(b+t*I-s)) -
      (∫ t : ℝ, F (a+t*I)/(a+t*I-s)) = (2*Real.pi:ℝ) * F s := by
  let c : ℂ := ⟨b+1,s.im⟩
  let G : ℂ → ℂ := fun z => dslope F s z + F s*(z-c)⁻¹
  have hc : b < c.re := by dsimp [c]; linarith
  have hab := ha.trans hb
  have hci : c.im = s.im := rfl
  have hDs : Differentiable ℂ (dslope F s) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope (by simp)]
    exact hF.differentiableOn
  have hcn {z : ℂ} (hz : z.re ∈ Icc a b) : z-c ≠ 0 := by
    intro h
    have he := congrArg Complex.re (sub_eq_zero.mp h)
    linarith [hz.2]
  have hd (z : ℂ) (hz : z.re ∈ Icc a b) : DifferentiableAt ℂ G z := by
    apply (hDs z).add
    fun_prop (disch := exact hcn hz)
  have hval {z : ℂ} (hz : z ≠ s) : G z = F z/(z-s) - F s*reference s c z := by
    dsimp [G, reference]
    rw [dslope_of_ne _ hz, slope_def_field]
    simp only [div_eq_mul_inv]
    ring
  have hG : StripDecay a b G := by
    obtain ⟨C, hC, hDF⟩ := hD
    let D := (3+2*s.im^2)*‖s-c‖
    refine strip_decay_of_tail (u := s.im) (C := C+‖F s‖*D)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt) ?_
    intro z hz ht
    have hzs : z ≠ s := by
      intro h
      subst z
      norm_num at ht
    have hf := mul_le_mul (hDF z hz) (inv_tail ht) (norm_nonneg _) hC
    have hr := mul_le_mul_of_nonneg_left (reference_tail hci ht) (norm_nonneg (F s))
    calc
      _ ≤ (1+z.im^2)*(‖F z/(z-s)‖+‖F s*reference s c z‖) := by
        rw [hval hzs]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = ((1+z.im^2)*‖F z‖)*‖(z-s)⁻¹‖ + ‖F s‖*((1+z.im^2)*‖reference s c z‖) := by
        rw [div_eq_mul_inv, norm_mul, norm_mul]
        ring
      _ ≤ _ := by simpa only [D,mul_one] using add_le_add hf hr
  have hshift := vertical_integral_shift hab.le hd hG
  have hline (x : ℝ) (hx : x ∈ Icc a b) (hsx : x ≠ s.re) :
      (∫ t : ℝ, F (x+t*I)/(x+t*I-s)) = (∫ t : ℝ, G (x+t*I)) +
        F s * ∫ t : ℝ, reference s c (x+t*I) := by
    have hGx : Integrable (fun t : ℝ => G (x+t*I)) := hG.vertical hx
      (continuous_iff_continuousAt.mpr fun t =>
        (hd _ (by simpa using hx)).continuousAt.comp (f := fun t : ℝ => (x:ℂ)+t*I) (by fun_prop))
    have hcx : x ≠ c.re := ne_of_lt (hx.2.trans_lt hc)
    have hn (p : ℂ) (hp : x ≠ p.re) (t : ℝ) : (x:ℂ)+t*I-p ≠ 0 := by
      intro h
      have he := congrArg Complex.re (sub_eq_zero.mp h)
      exact hp (by simpa using he)
    have hRx : Integrable (fun t : ℝ => reference s c (x+t*I)) := by
      apply (reference_decay (a := x) (b := x) hci (by simpa using hsx.symm)
        (by simpa using hcx.symm)).vertical ⟨le_rfl, le_rfl⟩
      unfold reference
      fun_prop (disch := first | apply hn s hsx | apply hn c hcx)
    have he (t : ℝ) : F (x+t*I)/(x+t*I-s) = G (x+t*I)+F s*reference s c (x+t*I) :=
      (sub_eq_iff_eq_add.mp (hval (sub_ne_zero.mp (hn s hsx t))).symm)
    simp_rw [he]
    rw [integral_add hGx (hRx.const_mul _), integral_const_mul]
  rw [hline b ⟨hab.le,le_rfl⟩ hb.ne', hline a ⟨le_rfl,hab.le⟩ ha.ne,
    hshift, reference_integral hci hb.ne' hc.ne, reference_integral hci ha.ne (hab.trans hc).ne]
  rw [abs_of_pos (sub_pos.mpr hb), abs_of_neg (sub_neg.mpr ha),
    abs_of_neg (sub_neg.mpr hc), abs_of_neg (sub_neg.mpr (hab.trans hc))]
  have hneg (t : ℝ) (ht : t ≠ 0) : t / -t = -1 := by field_simp
  rw [div_self (sub_ne_zero.mpr hb.ne'), hneg _ (sub_ne_zero.mpr ha.ne),
    hneg _ (sub_ne_zero.mpr hc.ne), hneg _ (sub_ne_zero.mpr (hab.trans hc).ne)]
  push_cast
  ring

section Completion

open NumberField StageThreeGaussian

variable (K : Type) [Field K] [NumberField K]

def rightIntegral (s : ℂ) : ℂ :=
  (∫ t : ℝ, integrand K s (10+t*I))/(2*(Real.pi:ℂ))

theorem gaussian_identity (s : ℂ) (ha : -9 < s.re) (hb : s.re < 10) :
    StageThreeCompletion.xi K s = rightIntegral K s + rightIntegral K (1-s) := by
  obtain ⟨C, hC, hxi⟩ := StageThreeCompletion.strip_bound K (-9) 10
  have h := shift_across (F := fun z => StageThreeCompletion.xi K z * gaussian s z) ha hb
    ((StageThreeCompletion.entire K).mul (by unfold gaussian; fun_prop)) (weighted_decay hC hxi s)
  have hnorm : (∫ t : ℝ, integrand K s (10+t*I)) -
      (∫ t : ℝ, integrand K s (-9+t*I)) = (2*(Real.pi:ℂ))*StageThreeCompletion.xi K s := by
    simpa [integrand, gaussian, mul_assoc, ofReal_mul] using h
  have href (z : ℂ) : integrand K s (1-z) = -integrand K (1-s) z := by
    unfold integrand gaussian
    rw [StageThreeCompletion.reflection, show (1-z)-s = -(z-(1-s)) by ring, neg_sq, div_neg]
  have he (t : ℝ) : integrand K s (-9+t*I) = -integrand K (1-s) (10+(-t)*I) := by
    rw [← href, show (1:ℂ)-(10+(-t)*I) = -9+t*I by ring]
  have hflip : (∫ t : ℝ, integrand K (1-s) (10+(-t)*I)) =
      ∫ t : ℝ, integrand K (1-s) (10+t*I) := by
    have h' := MeasureTheory.Measure.integral_comp_mul_right
      (fun t : ℝ => integrand K (1-s) (10+t*I)) (-1)
    simpa using h'
  simp_rw [he, integral_neg, hflip, sub_neg_eq_add] at hnorm
  rw [rightIntegral, rightIntegral, ← add_div, hnorm]
  exact (mul_div_cancel_left₀ _
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).symm

end Completion

end OMA.StageThreeCauchyPole

#print axioms OMA.StageThreeCauchyPole.shift_across
#print axioms OMA.StageThreeCauchyPole.gaussian_identity
