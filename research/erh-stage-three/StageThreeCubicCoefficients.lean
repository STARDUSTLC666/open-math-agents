import StageThreeCubicGrid
import StageThreeTaylor

/-! Cauchy transfer from the finite contour grid to the completed-zeta jet. -/
noncomputable section
namespace OMA.StageThreeCubicCoefficients

set_option maxRecDepth 4000

open Complex NumberField Metric Set
open StageThreeCubicContour StageThreeCubicError StageThreeCubicGrid
open StageThreeCubicDirichlet StageThreeGaussian StageThreeGaussianGridTail
open scoped PowerSeries

variable (K : Type) [Field K] [NumberField K]

private theorem sample_diff (N : ℕ) (z : ℂ) {s : ℂ} (hs : s ≠ z) :
    DifferentiableAt ℂ (fun w => rightIntegrand K (finiteZeta K N) w z) s := by
  unfold rightIntegrand gaussian
  exact (by fun_prop : DifferentiableAt ℂ (fun w =>
    z*(z-1)*arch K z*finiteZeta K N z*exp ((z-w)^2/32)) s).div
      (by fun_prop) (sub_ne_zero.mpr (Ne.symm hs))

private theorem finite_grid_diff (N : ℕ) {s : ℂ} (hs : s.re < 10) :
    DifferentiableAt ℂ (finiteGrid K N) s := by
  let f (j : ℤ) (w : ℂ) :=
    rightIntegrand K (finiteZeta K N) w (line 10 ((1/5)*(j : ℝ)))
  have h (j : ℤ) : DifferentiableAt ℂ (f j) s := by
    apply sample_diff
    intro he
    have hr := congrArg Complex.re he
    rw [line_re] at hr
    linarith
  change DifferentiableAt ℂ (fun w => (1/5 : ℝ) •
    (f 0 w + ∑ j ∈ Finset.range 720, (f ((j:ℤ)+1) w + f (-((j:ℤ)+1)) w))) s
  have hsum := DifferentiableAt.fun_sum (u := Finset.range 720)
    (fun j _ => (h ((j:ℤ)+1)).add (h (-((j:ℤ)+1))))
  exact ((h 0).add hsum).const_smul (1/5 : ℝ)

private theorem approximation_diff {s : ℂ} (hl : -9 < s.re) (hu : s.re < 10) :
    DifferentiableAt ℂ (xiApproximation K) s := by
  have h : (1-s).re < 10 := by simp only [sub_re, one_re]; linarith
  have href : DifferentiableAt ℂ (fun w : ℂ => 1-w) s := by fun_prop
  unfold xiApproximation
  exact ((finite_grid_diff K 8192 hu).add
    ((finite_grid_diff K 8192 h).comp s href)).div_const _

private theorem approximation_analytic {s : ℂ} (hl : -9 < s.re) (hu : s.re < 10) :
    AnalyticAt ℂ (xiApproximation K) s := by
  let U := {w : ℂ | -9 < w.re ∧ w.re < 10}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  have hD : DifferentiableOn ℂ (xiApproximation K) U :=
    fun _ h => (approximation_diff K h.1 h.2).differentiableWithinAt
  exact hD.analyticAt (hU.mem_nhds (show s ∈ U from ⟨hl, hu⟩))

/-- An error bound for the finite contour applies to every Taylor coefficient
at two with the same constant. -/
theorem xi_coeff_error (j : ℕ) :
    ‖StageThreeCauchy.coeff (StageThreeCompletion.xi K) 2 j -
      StageThreeCauchy.coeff (xiApproximation K) 2 j‖ ≤ xiErrorBound K := by
  apply StageThreeCauchy.unit_circle_coeff_error
  · exact (StageThreeCompletion.entire K).analyticAt 2
  · apply approximation_analytic K <;> norm_num
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]
    intro w hw
    have hc := (centers_of_disk (show ‖w-2‖ ≤ 1 from by
      simpa only [mem_closedBall, dist_eq_norm] using hw)).1
    exact ((StageThreeCompletion.entire K w).sub (approximation_diff K
      (by linarith [hc.1]) (by linarith [hc.2.1]))).differentiableWithinAt
  · intro z hz
    exact xi_approximation_error K (by
      simp only [mem_sphere, dist_eq_norm] at hz
      exact hz.le)

end OMA.StageThreeCubicCoefficients

#print axioms OMA.StageThreeCubicCoefficients.xi_coeff_error
