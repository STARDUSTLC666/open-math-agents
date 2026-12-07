import StageThreeInverse
import StageThreeCoverage
import StageThreeInverseChecks

/-! Conditional B = 3 stage with the field identifications and inverse inequalities proved. -/
noncomputable section
namespace OMA.StageThreeConditional
open Polynomial PresentationTests StageThreeCoverage StageThreeInverseChecks StageThreeInverse
open scoped Polynomial

/-- These bounds refer to the actual normalized Taylor coefficients. -/
def IntervalInputs : Prop := ∀ i : Fin 68,
  letI : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
  InBox (rowAt i.val) (AdjoinRoot ((model i).poly ℚ))

theorem stage_of_intervals (h : IntervalInputs) : stage 3 4 := by
  apply stage_of_models
  intro i
  let : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
  exact pass_of_box _ (checked i).2.1 (checked i).1 _ (h i)

theorem remaining_after_four (h : IntervalInputs) :
    SiteH2 ↔ ∀ B : ℕ, 4 ≤ B → ∃ n ≥ B, stage B n := by
  refine StageThreeStart.remaining_stages.trans ⟨fun h' B hB => h' B (by omega), ?_⟩
  intro h' B hB
  by_cases h4 : 4 ≤ B
  · exact h' B h4
  · have : B = 3 := by omega
    subst B
    exact ⟨4, by decide, stage_of_intervals h⟩

/-- The constant coefficient of the rational row is already inside its recorded interval. -/
theorem rational_constant (hj : 0 < (rowAt 0).floors.length) :
    let i : Fin 68 := 0
    letI : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
    let K := AdjoinRoot ((model i).poly ℚ)
    ((rowAt 0).floors[0] : ℝ) ≤ 2^(rowAt 0).bits * (scaled K 0).re ∧
      2^(rowAt 0).bits * (scaled K 0).re ≤ ((rowAt 0).floors[0] : ℝ) + 1 := by
  dsimp only
  let i : Fin 68 := 0
  let : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
  let K := AdjoinRoot ((model i).poly ℚ)
  have hdegree : ((model i).poly ℚ).natDegree = 1 :=
    ((model i).monicDegree ℚ).natDegree_eq.trans (by rfl)
  have hK : Module.finrank ℚ K = 1 := finrank_quotient_span_eq_natDegree.trans hdegree
  have hb := StageTwoInputs.degree_one_constant_box K hK
  have hs : scaled K 0 = StageTwoInputs.scaled K 0 := by simp [scaled, StageTwoInputs.scaled]
  have hfloor : (rowAt 0).floors[0]'hj = 7064938021 := rfl
  have hbits : (rowAt 0).bits = 32 := (checked (0 : Fin 68)).2.2
  change ((rowAt 0).floors[0] : ℝ) ≤ 2^(rowAt 0).bits * (scaled K 0).re ∧
    2^(rowAt 0).bits * (scaled K 0).re ≤ ((rowAt 0).floors[0] : ℝ) + 1
  rw [hfloor, hbits, hs]
  norm_num at hb ⊢
  constructor
  · linarith only [hb.1]
  · linarith only [hb.2]

end OMA.StageThreeConditional

#print axioms OMA.StageThreeConditional.stage_of_intervals
#print axioms OMA.StageThreeConditional.remaining_after_four
#print axioms OMA.StageThreeConditional.rational_constant
