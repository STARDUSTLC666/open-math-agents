import StageThreeQuadraticBoxes
import StageTwoAllQuadraticRows

/-! Transport the seven already identified quadratic Dirichlet factors to the larger census. -/
noncomputable section
namespace OMA.StageThreeOldQuadratics
open NumberField Polynomial StageTwoRows StageTwoCoverage StageTwoQuadraticTables
open StageThreeCoverage StageThreeFieldKernel StageThreeSeriesBoxes StageThreeRationalBoxes
open StageThreeQuadraticAnalytic StageThreeQuadraticBoxes
open scoped Polynomial

def index : Model → Fin 68
  | .rat => 0
  | .neg8 => 4
  | .neg7 => 2
  | .neg4 => 5
  | .neg3 => 3
  | .pos5 => 8
  | .pos8 => 6
  | .pos12 => 7

private def shift : Model → ℚ
  | .neg7 | .neg3 | .pos5 => 1
  | _ => 0

private theorem presentation (d : Model) (hd : d ≠ .rat) :
    taylor (shift d) ((model (index d)).poly ℚ) = rep d := by
  have translate (c : ℤ) : taylor 1 (quad (-1) c) = quad 1 c := by
    simp only [quad, map_add, taylor_X_pow, taylor_mul, taylor_C, taylor_X]
    simp only [Int.cast_neg, Int.cast_one, map_neg, map_one]
    ring
  cases d with
  | rat => exact (hd rfl).elim
  | neg8 => exact taylor_zero _
  | neg7 => exact translate 2
  | neg4 => exact taylor_zero _
  | neg3 => exact translate 1
  | pos5 => exact translate (-1)
  | pos8 => exact taylor_zero _
  | pos12 => exact taylor_zero _

theorem irreducible (d : Model) (hd : d ≠ .rat) : Irreducible (rep d) := by
  rw [← presentation d hd]
  exact (MulEquiv.irreducible_iff (taylorEquiv (shift d)).toMulEquiv).mpr (model_irreducible (index d))

def modelsEquiv (d : Model) (hd : d ≠ .rat) :
    AdjoinRoot ((model (index d)).poly ℚ) ≃ₐ[ℚ] AdjoinRoot (rep d) := by
  refine Ideal.quotientEquivAlg (Ideal.span {((model (index d)).poly ℚ)}) (Ideal.span {rep d})
    (taylorEquiv (shift d)) ?_
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {rep d} = Ideal.span {taylor (shift d) ((model (index d)).poly ℚ)}
  rw [presentation d hd]

theorem norm_char (d : Model) (r : ZMod (modulus d)) : ‖char d r‖ ≤ 1 := by
  change ‖(val d r:ℂ)‖ ≤ 1
  rcases values_three d r with h | h | h <;> simp [h]

def data (d : Model) (r : ℕ) : ℤ := (values d)[r]?.getD 0

theorem table_agrees (d : Model) (r : ℕ) (hr : r < modulus d) :
    char d (r : ZMod (modulus d)) = (data d r:ℂ) := by
  change (val d (r : ZMod (modulus d)):ℂ) = (data d r:ℂ)
  simp only [val, data, ZMod.val_natCast_of_lt hr]

theorem counts (d : Model) (hd : d ≠ .rat) [Fact (Irreducible (rep d))] :
    StageTwoQuadraticFactor.Counts (AdjoinRoot (rep d)) (char d) :=
  counts_of_local d (StageTwoAllQuadraticRows.seven_counts d hd)

private theorem degree (d : Model) [Fact (Irreducible (rep d))] :
    Module.finrank ℚ (AdjoinRoot (rep d)) = 2 := by
  apply (finrank_quotient_span_eq_natDegree (f := rep d)).trans
  exact ((StageThreeFieldKernel.Equation.quadratic (bc d).1 (bc d).2).monicDegree ℚ).natDegree_eq

theorem pass_of_checked (d : Model) (hd : d ≠ .rat) {a : BSeries}
    (ha : Sound a (StageThreeTaylor.jet 0 (quadraticApprox (char d))))
    (hnear : ∀ j < 27, Near (scaledBox a j) ((StageTwoKernel.centers
      (StageThreeInverseChecks.rowAt (index d).val))[j]?.getD 0)) :
    letI : Fact (Irreducible ((model (index d)).poly ℚ)) := ⟨model_irreducible (index d)⟩
    LocalRootCriterion.Pass (AdjoinRoot ((model (index d)).poly ℚ)) (3/4) 4 := by
  let : Fact (Irreducible ((model (index d)).poly ℚ)) := ⟨model_irreducible (index d)⟩
  let : Fact (Irreducible (rep d)) := ⟨irreducible d hd⟩
  apply (PresentationTests.pass_congr (modelsEquiv d hd) (3/4) 4).mpr
  have h := StageThreeInverseChecks.checked (index d)
  exact StageThreeBudget.pass_of_coarse _ h.2.1 h.2.2
    (StageThreeBudget.checked_coarse (index d)) _
    (fit_of_near (char d) (norm_char d) _ (degree d) (counts d hd) (index d) ha hnear)

end OMA.StageThreeOldQuadratics

#print axioms OMA.StageThreeOldQuadratics.modelsEquiv
#print axioms OMA.StageThreeOldQuadratics.counts
#print axioms OMA.StageThreeOldQuadratics.pass_of_checked
