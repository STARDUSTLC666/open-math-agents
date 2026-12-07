import StageThreeOldQuadratics
import StageThreeRationalReplay
import StageThreeQuadraticLogData

/-! Reuse checked periodic Taylor coefficients before multiplying and substituting series. -/
noncomputable section
namespace OMA.StageThreeQuadraticReplay

open StageTwoRows StageTwoQuadraticTables StageThreeOldQuadratics
open StageThreeSeriesBoxes StageThreeQuadraticBoxes StageThreeCayleyBoxes
open StageThreeQuadraticLogData StageThreeRationalBoxes
open StageThreeFixed (Box Contains)

def rowSum (d : Model) : BSeries := periodicSumWith logBox (modulus d) 512 (data d)

def rowL (d : Model) (table : Array Box) : BSeries :=
  let q := modulus d
  times (StageThreeRatioBoxes.coeffBox (logBox q) q 1 2) (fun j => table[j]?.getD (rowSum d j))

def rowApprox (d : Model) (table : Array Box) : BSeries :=
  fromCenter 7 (times StageThreeRationalReplay.checkedInputs (rowL d table))

def rowCenter (d : Model) (j : ℕ) : ℤ :=
  (StageTwoKernel.centers (StageThreeInverseChecks.rowAt (index d).val))[j]?.getD 0

abbrev RowPass (d : Model) : Prop :=
  letI : Fact (Irreducible ((StageThreeCoverage.model (index d)).poly ℚ)) :=
    ⟨StageThreeCoverage.model_irreducible (index d)⟩
  LocalRootCriterion.Pass (AdjoinRoot ((StageThreeCoverage.model (index d)).poly ℚ)) (3/4) 4

theorem pass_of_replay (d : Model) (hd : d ≠ .rat) (table : Array Box)
    (hrat : Sound StageThreeRationalReplay.checkedInputs
      (StageThreeTaylor.jet 2 (StageThreeRationalAnalytic.approximation 1 512)))
    (hl : ∀ m, 0 < m → m ≤ 513 * modulus d → Contains (logBox m) (Real.log m))
    (hsize : table.size = 27)
    (hval : ∀ j : Fin 27, table[j.val]? = some (rowSum d j))
    (hnear : ∀ j < 27, Near (scaledBox (rowApprox d table) j) (rowCenter d j)) :
    RowPass d := by
  have he : (fun j => table[j]?.getD (rowSum d j)) = rowSum d := by
    funext j
    by_cases h : j < 27
    · rw [hval ⟨j,h⟩, Option.getD_some]
    · have hnone : table[j]? = none := Array.getElem?_eq_none (by omega)
      rw [hnone, Option.getD_none]
  have hL : Sound (rowL d table)
      (StageThreeTaylor.jet 2 (StageThreePeriodic.approximationPeriodic (char d) 512)) := by
    unfold rowL
    rw [he]
    exact periodicBoxWith_sound 512 (data d) (char d) (table_agrees d) hl
  apply pass_of_checked d hd (a := rowApprox d table)
  · exact quadraticBox_sound (char d) hrat hL
  · exact hnear

end OMA.StageThreeQuadraticReplay

#print axioms OMA.StageThreeQuadraticReplay.pass_of_replay
