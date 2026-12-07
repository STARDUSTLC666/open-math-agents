import StageThreeExtraQuadratics
import StageThreeQuadraticBoxes
import StageThreeRationalReplay
import StageThreeExtraQuadraticLogData

/-! Replay the four new quadratic Dirichlet factors and fit the checked inverse certificates. -/
noncomputable section
namespace OMA.StageThreeExtraQuadraticReplay

open StageThreeExtraQuadraticOrders (Family K index)
open StageThreeExtraQuadraticSymbols (char modulus val values)
open StageThreeQuadraticBoxes StageThreeSeriesBoxes StageThreeCayleyBoxes StageThreeRationalBoxes
open StageThreeExtraQuadraticLogData (logBox)
open StageThreeFixed (Box Contains)

def data (d : Family) (r : ℕ) : ℤ := (values d)[r]?.getD 0

private theorem table_agrees (d : Family) (r : ℕ) (hr : r < modulus d) :
    char d (r : ZMod (modulus d)) = (data d r : ℂ) := by
  change (val d (r : ZMod (modulus d)) : ℂ) = (data d r : ℂ)
  simp only [val, data, ZMod.val_natCast_of_lt hr]

def rowSum (d : Family) : BSeries := periodicSumWith logBox (modulus d) 512 (data d)

def rowApprox (d : Family) (table : Array Box) : BSeries :=
  let q := modulus d
  let L := times (StageThreeRatioBoxes.coeffBox (logBox q) q 1 2)
    (fun j => table[j]?.getD (rowSum d j))
  fromCenter 7 (times StageThreeRationalReplay.checkedInputs L)

def rowCenter (d : Family) (j : ℕ) : ℤ :=
  (StageTwoKernel.centers (StageThreeInverseChecks.rowAt (index d).val))[j]?.getD 0

abbrev RowPass (d : Family) : Prop := LocalRootCriterion.Pass (K d) (3/4) 4

theorem pass_of_replay (d : Family) (table : Array Box)
    (hl : ∀ m, 0 < m → m ≤ 513 * modulus d → Contains (logBox m) (Real.log m))
    (_hsize : table.size = 27)
    (hval : ∀ j : Fin 27, table[j.val]? = some (rowSum d j))
    (hnear : ∀ j < 27, Near (scaledBox (rowApprox d table) j) (rowCenter d j)) :
    RowPass d := by
  have he : (fun j => table[j]?.getD (rowSum d j)) = rowSum d := by
    funext j
    by_cases h : j < 27
    · rw [hval ⟨j,h⟩, Option.getD_some]
    · have hnone : table[j]? = none := Array.getElem?_eq_none (by omega)
      rw [hnone, Option.getD_none]
  have ha : Sound (rowApprox d table) (StageThreeTaylor.jet 0
      (StageThreeQuadraticAnalytic.quadraticApprox (char d))) := by
    unfold rowApprox
    rw [he]
    exact quadraticBox_sound (char d) StageThreeRationalReplay.inputs_sound
      (periodicBoxWith_sound 512 (data d) (char d) (table_agrees d) hl)
  have hi := StageThreeInverseChecks.checked (index d)
  exact StageThreeBudget.pass_of_coarse _ hi.2.1 hi.2.2
    (StageThreeBudget.checked_coarse (index d)) (K d)
    (fit_of_near (char d) (StageThreeExtraQuadratics.norm_char d) (K d)
      (StageThreeExtraQuadratics.degree d) (StageThreeExtraQuadratics.counts d) (index d) ha hnear)

end OMA.StageThreeExtraQuadraticReplay

#print axioms OMA.StageThreeExtraQuadraticReplay.pass_of_replay
