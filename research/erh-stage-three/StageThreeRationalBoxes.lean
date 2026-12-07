import StageThreeApproximationBoxes
import StageThreeCayleyBoxes
import StageThreeBudget

/-! The rational Taylor row and its comparison with the inverse certificate. -/
noncomputable section
namespace OMA.StageThreeRationalBoxes
open StageThreeApproximationBoxes StageThreeCayleyBoxes StageThreeSeriesBoxes
open StageThreeRationalAnalytic StageThreeTaylor
open StageThreeFiniteTaylor (jet_approximation)
open StageThreeFixed (Box mul ratio)
open scoped PowerSeries

/-- Scale the coefficient for the radius-three-quarters test disk. -/
def scaledBox (a : BSeries) (j : ℕ) : Box := mul (ratio (3^j) (4^j)) (a j)

theorem scaledBox_sound {a : BSeries} {f : ℂ → ℂ} (h : Sound a (jet 0 f)) (j : ℕ) :
    Encloses (scaledBox a j) ((((3/4:ℝ)^j : ℝ):ℂ) * StageThreeCauchy.coeff f 0 j) := by
  unfold scaledBox
  have hs := enc_ratio (3^j) (4^j) (by positivity)
  push_cast at hs
  rw [← div_pow] at hs
  push_cast
  apply enc_mul hs
  simpa only [StageThreeTaylor.coeff_jet, StageThreeCauchy.coeff] using h j

def rationalBoxes : BSeries := fromCenter 6 (approximationBox 1 1 512)

theorem rational_sound : Sound rationalBoxes (jet 0 rationalApprox) := by
  have ha := approximation_analytic (a := 1) (by norm_num) 512 (by norm_num : (2:ℂ) ≠ 1)
  change Sound rationalBoxes (jet 0 (fun w => (1-w)^6 * (GridConjugation.coord w-1) *
    approximation 1 512 (GridConjugation.coord w)))
  rw [StageThreeCayleyJet.cayley 6 ha, jet_approximation (by norm_num : 0 < (1:ℝ)) 512]
  apply fromCenter_sound
  simpa using approximationBox_sound (a := 1) (b := 1) (by decide) (by decide) 512

/-- An error of at most two to the power minus nineteen around a center with denominator `2^33`. -/
def Near (a : Box) (c : ℤ) : Prop :=
  c*2^63-2^77 ≤ a.lo ∧ a.hi ≤ c*2^63+2^77

instance (a : Box) (c : ℤ) : Decidable (Near a c) := by unfold Near; infer_instance

theorem near_sound {a : Box} {c : ℤ} {z : ℂ} (h : Near a c) (hz : Encloses a z) :
    ‖z-(c:ℂ)/2^33‖ ≤ 1/2^19 := by
  obtain ⟨x,rfl,hx⟩ := hz
  have hl : (c:ℝ)*2^63-2^77 ≤ (a.lo:ℝ) := by exact_mod_cast h.1
  have hu : (a.hi:ℝ) ≤ (c:ℝ)*2^63+2^77 := by exact_mod_cast h.2
  have hL := hl.trans hx.1
  have hU := hx.2.trans hu
  have hC : (c:ℂ)/2^33 = Complex.ofReal ((c:ℝ)/2^33) := by push_cast; rfl
  rw [hC, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  norm_num [StageThreeFixed.scale] at hL hU ⊢
  exact ⟨by linarith only [hL], by linarith only [hU]⟩

def center (j : ℕ) : ℤ :=
  (StageTwoKernel.centers (StageThreeInverseChecks.rowAt 0))[j]?.getD 0

theorem actual_near (j : ℕ) (hj : j < 27) (hc : Near (scaledBox rationalBoxes j) (center j)) :
    ‖StageThreeInverse.scaled ℚ j - (center j:ℂ)/2^33‖ ≤ 1/2^18 := by
  have ha := rational_scaled_error j hj
  have hb := near_sound hc (scaledBox_sound rational_sound j)
  have h := norm_sub_le (StageThreeInverse.scaled ℚ j -
    (((3/4:ℝ)^j:ℝ):ℂ) * StageThreeCauchy.coeff rationalApprox 0 j)
    ((center j:ℂ)/2^33 - (((3/4:ℝ)^j:ℝ):ℂ) * StageThreeCauchy.coeff rationalApprox 0 j)
  rw [sub_sub_sub_cancel_right, norm_sub_rev ((center j:ℂ)/2^33)] at h
  exact (h.trans (add_le_add ha hb)).trans (by norm_num)

end OMA.StageThreeRationalBoxes

#print axioms OMA.StageThreeRationalBoxes.rational_sound
#print axioms OMA.StageThreeRationalBoxes.near_sound
#print axioms OMA.StageThreeRationalBoxes.actual_near
