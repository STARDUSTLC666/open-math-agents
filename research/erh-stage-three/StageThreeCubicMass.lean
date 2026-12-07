import StageThreeCubicMajorant
import StageThreeCubicDirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-! The absolute Dedekind Dirichlet mass at two is at most eight in degree at most three. -/
noncomputable section
namespace OMA.StageThreeCubicMass

open Complex NumberField ArithmeticFunction StageThreeCubicMajorant

private theorem natural_term_norm (f : ℕ → ℕ) (n : ℕ) :
    ‖LSeries.term (fun k => (f k : ℂ)) 2 n‖ =
      (LSeries.term (fun k => (f k : ℂ)) 2 n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have he : LSeries.term (fun k => (f k : ℂ)) 2 n =
      ((f n : ℝ) / (n : ℝ)^2 : ℝ) := by
    rw [LSeries.term_of_ne_zero hn, Complex.cpow_two]
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rfl

private theorem divisorThree_coe : (fun n => (divisorThree n : ℂ)) =
    ⇑((↑zeta : ArithmeticFunction ℂ) *
      ((↑zeta : ArithmeticFunction ℂ) * (↑zeta : ArithmeticFunction ℂ))) := by
  funext n
  change (↑divisorThree : ArithmeticFunction ℂ) n = _
  rw [divisorThree, ArithmeticFunction.natCoe_mul, ArithmeticFunction.natCoe_mul]

private theorem majorant_summable :
    LSeriesSummable (fun n => (divisorThree n : ℂ)) 2 := by
  let z : ArithmeticFunction ℂ := (↑zeta : ArithmeticFunction ℂ)
  have hz : LSeriesSummable z 2 :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr (by norm_num)
  have hzz : LSeriesSummable (z*z : ArithmeticFunction ℂ) 2 :=
    ArithmeticFunction.LSeriesSummable_mul hz hz
  have h3 : LSeriesSummable (z*(z*z) : ArithmeticFunction ℂ) 2 :=
    ArithmeticFunction.LSeriesSummable_mul hz hzz
  rw [divisorThree_coe]
  exact h3

private theorem majorant_value :
    LSeries (fun n => (divisorThree n : ℂ)) 2 = (riemannZeta 2)^3 := by
  let z : ArithmeticFunction ℂ := (↑zeta : ArithmeticFunction ℂ)
  have hz : LSeriesSummable z 2 :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr (by norm_num)
  have hzz : LSeriesSummable (z*z : ArithmeticFunction ℂ) 2 :=
    ArithmeticFunction.LSeriesSummable_mul hz hz
  have hv2 := ArithmeticFunction.LSeries_mul' hz hz
  have hv3 := ArithmeticFunction.LSeries_mul' hz hzz
  have hvz : LSeries z 2 = riemannZeta 2 :=
    ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num)
  rw [hv2, hvz] at hv3
  rw [divisorThree_coe]
  exact hv3.trans (by ring)

/-- The only field hypothesis in the mass estimate is its degree bound. -/
theorem mass_le_eight (K : Type) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K ≤ 3) : StageThreeCubicDirichlet.mass K 2 ≤ 8 := by
  have hS := majorant_summable
  have hK := DedekindMellin.summable K (s := (2 : ℂ)) (by norm_num)
  have hle : StageThreeCubicDirichlet.mass K 2 ≤
      ∑' n, ‖LSeries.term (fun k => (divisorThree k : ℂ)) 2 n‖ := by
    apply hK.norm.tsum_le_tsum _ hS.norm
    intro n
    by_cases hn : n = 0
    · subst n; simp
    apply LSeries.norm_term_le
    simpa only [Complex.norm_natCast] using
      (Nat.cast_le (α := ℝ)).mpr (count_le K hd hn)
  have he : (∑' n, ‖LSeries.term (fun k => (divisorThree k : ℂ)) 2 n‖) =
      ((riemannZeta 2)^3).re := by
    rw [← majorant_value, LSeries, Complex.re_tsum hS]
    exact tsum_congr (natural_term_norm divisorThree)
  rw [he, riemannZeta_two] at hle
  have hp : 0 ≤ Real.pi := Real.pi_pos.le
  have hp' : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
  have hb : Real.pi^2/6 ≤ 2 := by
    nlinarith [mul_self_le_mul_self hp hp']
  have h0 : 0 ≤ Real.pi^2/6 := by positivity
  have hc : (Real.pi^2/6)^3 ≤ (2 : ℝ)^3 := pow_le_pow_left₀ h0 hb 3
  have he' : (((Real.pi : ℂ)^2/6)^3).re = (Real.pi^2/6)^3 := by
    norm_cast
  rw [he'] at hle
  norm_num at hc
  exact hle.trans hc

end OMA.StageThreeCubicMass

#print axioms OMA.StageThreeCubicMass.mass_le_eight
