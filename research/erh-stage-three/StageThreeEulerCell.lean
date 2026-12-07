import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The degree-six Euler–Maclaurin formula on one unit interval. -/
noncomputable section
namespace OMA.StageThreeEulerCell
open Set MeasureTheory

def b1 (x : ℝ) := x - 1/2
def b2 (x : ℝ) := (x^2 - x + 1/6)/2
def b3 (x : ℝ) := (x^3 - (3/2)*x^2 + x/2)/6
def b4 (x : ℝ) := (x^4 - 2*x^3 + x^2 - 1/30)/24
def b5 (x : ℝ) := (x^5 - (5/2)*x^4 + (5/3)*x^3 - x/6)/120
def b6 (x : ℝ) := (x^6 - 3*x^5 + (5/2)*x^4 - x^2/2 + 1/42)/720

private theorem bd1 (x : ℝ) : HasDerivAt b1 1 x := by
  exact (hasDerivAt_id x).sub_const (1/2 : ℝ)

private theorem bd2 (x : ℝ) : HasDerivAt b2 (b1 x) x := by
  refine (((((hasDerivAt_id x).pow 2).sub (hasDerivAt_id x)).add_const (1/6)).div_const 2).congr_deriv ?_
  simp [b1]
  ring

private theorem bd3 (x : ℝ) : HasDerivAt b3 (b2 x) x := by
  refine (((((hasDerivAt_id x).pow 3).sub (((hasDerivAt_id x).pow 2).const_mul (3/2))).add
    ((hasDerivAt_id x).div_const 2)).div_const 6).congr_deriv ?_
  simp [b2]
  ring

private theorem bd4 (x : ℝ) : HasDerivAt b4 (b3 x) x := by
  refine ((((((hasDerivAt_id x).pow 4).sub (((hasDerivAt_id x).pow 3).const_mul 2)).add
    ((hasDerivAt_id x).pow 2)).sub_const (1/30)).div_const 24).congr_deriv ?_
  simp [b3]
  ring

private theorem bd5 (x : ℝ) : HasDerivAt b5 (b4 x) x := by
  refine ((((((hasDerivAt_id x).pow 5).sub (((hasDerivAt_id x).pow 4).const_mul (5/2))).add
    (((hasDerivAt_id x).pow 3).const_mul (5/3))).sub ((hasDerivAt_id x).div_const 6)).div_const 120).congr_deriv ?_
  simp [b4]
  ring

private theorem bd6 (x : ℝ) : HasDerivAt b6 (b5 x) x := by
  refine (((((((hasDerivAt_id x).pow 6).sub (((hasDerivAt_id x).pow 5).const_mul 3)).add
    (((hasDerivAt_id x).pow 4).const_mul (5/2))).sub (((hasDerivAt_id x).pow 2).div_const 2)).add_const
    (1/42)).div_const 720).congr_deriv ?_
  simp [b5]
  ring

theorem kernel_bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |b6 x| ≤ 1/30240 := by
  let u := x*(1-x)
  have hu : 0 ≤ u := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hU : u ≤ 1/4 := by dsimp [u]; nlinarith only [sq_nonneg (x-1/2)]
  have h2 := pow_le_pow_left₀ hu hU 2
  have h3 := pow_le_pow_left₀ hu hU 3
  have he : b6 x = (1/42-u^3-u^2/2)/720 := by unfold b6; dsimp [u]; ring
  rw [he, abs_le]
  constructor
  · norm_num at h2 h3 ⊢
    linarith only [h2,h3]
  · linarith only [sq_nonneg u, pow_nonneg hu 3]

private theorem parts {u u' : ℝ → ℝ} {f f' : ℝ → ℂ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u')
    (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Icc (0:ℝ) 1)) :
    (∫ x in (0:ℝ)..1, u x • f' x) =
      u 1 • f 1 - u 0 • f 0 - ∫ x in (0:ℝ)..1, u' x • f x := by
  apply intervalIntegral.integral_smul_deriv_eq_deriv_smul (fun x _ => hu x)
  · simpa only [uIcc_of_le zero_le_one] using hf
  · exact hu'.intervalIntegrable _ _
  · exact hf'.intervalIntegrable_of_Icc zero_le_one

/-- Local quadrature identity. The boundary corrections telescope when cells are joined. -/
theorem unit {f0 f1 f2 f3 f4 f5 f6 : ℝ → ℂ}
    (h0 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f0 (f1 x) x)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f1 (f2 x) x)
    (h2 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f2 (f3 x) x)
    (h3 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f3 (f4 x) x)
    (h4 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f4 (f5 x) x)
    (h5 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f5 (f6 x) x)
    (h6 : ContinuousOn f6 (Icc (0:ℝ) 1)) :
    f0 0 = (∫ x in (0:ℝ)..1, f0 x) + (1/2:ℝ) • (f0 0 - f0 1) +
      (1/12:ℝ) • (f1 1 - f1 0) - (1/720:ℝ) • (f3 1 - f3 0) +
      (1/30240:ℝ) • (f5 1 - f5 0) - ∫ x in (0:ℝ)..1, b6 x • f6 x := by
  have H1 := parts bd1 continuous_const h0 (fun x hx => (h1 x hx).continuousAt.continuousWithinAt)
  have H2 := parts bd2 (by unfold b1; fun_prop) h1 (fun x hx => (h2 x hx).continuousAt.continuousWithinAt)
  have H3 := parts bd3 (by unfold b2; fun_prop) h2 (fun x hx => (h3 x hx).continuousAt.continuousWithinAt)
  have H4 := parts bd4 (by unfold b3; fun_prop) h3 (fun x hx => (h4 x hx).continuousAt.continuousWithinAt)
  have H5 := parts bd5 (by unfold b4; fun_prop) h4 (fun x hx => (h5 x hx).continuousAt.continuousWithinAt)
  have H6 := parts bd6 (by unfold b5; fun_prop) h5 h6
  norm_num [b1,b2,b3,b4,b5,b6, Complex.real_smul] at H1 H2 H3 H4 H5 H6
  norm_num [b6, Complex.real_smul]
  linear_combination -H1 + H2 - H3 + H4 - H5 + H6

end OMA.StageThreeEulerCell

#print axioms OMA.StageThreeEulerCell.kernel_bound
#print axioms OMA.StageThreeEulerCell.unit
