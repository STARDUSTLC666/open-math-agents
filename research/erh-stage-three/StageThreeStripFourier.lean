import StageThreeCubicError
import Mathlib.Analysis.Fourier.PoissonSummation

/-! Fourier bounds at the edges of a vertical strip, for the contour quadrature. -/
noncomputable section
namespace OMA.StageThreeStripFourier

open Complex MeasureTheory Set
open StageThreeCubicError (line line_re line_im)
open DedekindMellin (StripBound StripDecay vertical_integral_shift)
open scoped Real FourierTransform

private def phase (x w : ℝ) (z : ℂ) : ℂ :=
  exp ((↑(-2 * Real.pi * w) : ℂ) * (z - x))

private theorem norm_phase (x w : ℝ) (z : ℂ) :
    ‖phase x w z‖ = Real.exp (-2 * Real.pi * w * (z.re - x)) := by
  rw [phase, norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re, ofReal_re]

private theorem phase_bound {a b : ℝ} (x w : ℝ) : StripBound a b (phase x w) := by
  let f : ℝ → ℝ := fun v => Real.exp (-2 * Real.pi * w * (v-x))
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (f := f) (K := Icc a b) (by fun_prop)
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  rw [norm_phase]
  exact (hC (mem_image_of_mem f hz)).trans (le_max_left _ _)

private theorem fourier_eq (F : ℂ → ℂ) (x w : ℝ) :
    𝓕 (fun t : ℝ => F (line x t)) w =
      ∫ t : ℝ, F (line x t) * phase x w (line x t) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  rw [smul_eq_mul, mul_comm, phase, line, add_sub_cancel_left]
  have e : (↑(-2 * Real.pi * t * w) : ℂ) * I =
      (↑(-2 * Real.pi * w) : ℂ) * (↑t * I) := by
    push_cast
    ring
  rw [e]

/-- Shift a Fourier integral to any line inside the strip. The sign of the
frequency selects the edge on which the exponential prefactor decays. -/
theorem norm_fourier_le_edge {F : ℂ → ℂ} {a b x e : ℝ} (hx : x ∈ Icc a b)
    (he : e ∈ Icc a b)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → DifferentiableAt ℂ F z)
    (hD : StripDecay a b F) (w : ℝ) :
    ‖𝓕 (fun t : ℝ => F (line x t)) w‖ ≤
      Real.exp (-2 * Real.pi * w * (e-x)) * (∫ t : ℝ, ‖F (line e t)‖) := by
  let G := fun z => F z * phase x w z
  have hdiff (z : ℂ) (hz : z.re ∈ Icc a b) : DifferentiableAt ℂ G z :=
    (hd z hz).mul (by unfold phase; fun_prop)
  have hdecay : StripDecay a b G := hD.mul_bound (phase_bound x w)
  have shift {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      (∫ t : ℝ, G (line u t)) = ∫ t : ℝ, G (line v t) :=
    vertical_integral_shift huv (fun z hz => hdiff z ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩)
      (by
        obtain ⟨C, hC, hbnd⟩ := hdecay
        exact ⟨C, hC, fun z hz => hbnd z ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩⟩)
  have hline : (∫ t : ℝ, G (line x t)) = ∫ t : ℝ, G (line e t) := by
    rcases le_total x e with h | h
    · exact shift hx he h
    · exact (shift he hx h).symm
  rw [fourier_eq, show (fun t => F (line x t) * phase x w (line x t)) =
      (fun t => G (line x t)) by rfl, hline]
  calc
    _ ≤ ∫ t : ℝ, ‖G (line e t)‖ := norm_integral_le_integral_norm _
    _ = _ := by
      simp only [G, norm_mul, norm_phase, line_re]
      rw [integral_mul_const]
      exact mul_comm _ _

/-- Symmetric strips give decay in the absolute value of the frequency. -/
theorem norm_fourier_le {F : ℂ → ℂ} {x r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ z : ℂ, z.re ∈ Icc (x-r) (x+r) → DifferentiableAt ℂ F z)
    (hD : StripDecay (x-r) (x+r) F) (w : ℝ) :
    ‖𝓕 (fun t : ℝ => F (line x t)) w‖ ≤
      Real.exp (-2 * Real.pi * |w| * r) *
        max (∫ t : ℝ, ‖F (line (x-r) t)‖) (∫ t : ℝ, ‖F (line (x+r) t)‖) := by
  have hx : x ∈ Icc (x-r) (x+r) := ⟨by linarith, by linarith⟩
  by_cases hw : 0 ≤ w
  · have he : x+r ∈ Icc (x-r) (x+r) := ⟨by linarith, le_rfl⟩
    have h := norm_fourier_le_edge hx he hd hD w
    rw [abs_of_nonneg hw]
    have heq : x+r-x = r := by ring
    rw [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_nonneg _))
  · have he : x-r ∈ Icc (x-r) (x+r) := ⟨le_rfl, by linarith⟩
    have h := norm_fourier_le_edge hx he hd hD w
    rw [abs_of_neg (lt_of_not_ge hw)]
    have heq : -2 * Real.pi * w * (x-r-x) = -2 * Real.pi * (-w) * r := by ring
    rw [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_nonneg _))

end OMA.StageThreeStripFourier

#print axioms OMA.StageThreeStripFourier.norm_fourier_le_edge
#print axioms OMA.StageThreeStripFourier.norm_fourier_le
