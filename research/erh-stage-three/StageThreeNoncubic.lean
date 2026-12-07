import StageThreeQuadraticPass
import StageThreeExtraQuadraticLog13
import StageThreeExtraQuadraticLog14
import StageThreeExtraQuadraticLog15
import StageThreeExtraQuadraticLog16
import StageThreeExtraQuadraticLog17
import StageThreeExtraQuadraticLog18
import StageThreeExtraQuadraticLog19
import StageThreeExtraQuadraticLog20
import StageThreeExtraQuadraticLog21
import StageThreeExtraQuadraticNeg11
import StageThreeExtraQuadraticPos13
import StageThreeExtraQuadraticPos17
import StageThreeExtraQuadraticPos21

/-! Unconditional root exclusion for all stage-three representatives of degree at most two. -/
noncomputable section
namespace OMA.StageThreeNoncubic

open Polynomial StageThreeCoverage
open StageThreeExtraQuadraticOrders (Family)
open StageThreeExtraQuadraticLogData (logBox)
open StageThreeFixed (Contains)
open LocalRootCriterion

theorem log_sound (m : ℕ) (hm : 0 < m) (hmax : m ≤ 11264) :
    Contains (logBox m) (Real.log m) := by
  by_cases h : m ≤ 6656
  · rw [StageThreeExtraQuadraticLogData.logBox, if_pos h]
    exact StageThreeQuadraticPass.log_sound m hm h
  · let g := (m-6657)/512
    have hg : g < 9 := by dsimp [g]; omega
    have hlo : 6657+g*512 ≤ m := by dsimp [g]; omega
    have hhi : m < 6657+(g+1)*512 := by dsimp [g]; omega
    interval_cases g
    · exact StageThreeExtraQuadraticLog13.sound m (by omega) (by omega)
    · exact StageThreeExtraQuadraticLog14.sound m (by omega) (by omega)
    · exact StageThreeExtraQuadraticLog15.sound m (by omega) (by omega)
    · exact StageThreeExtraQuadraticLog16.sound m (by omega) (by omega)
    · exact StageThreeExtraQuadraticLog17.sound m (by omega) (by omega)
    · exact StageThreeExtraQuadraticLog18.sound m (by omega) (by omega)
    · exact StageThreeExtraQuadraticLog19.sound m (by omega) (by omega)
    · exact StageThreeExtraQuadraticLog20.sound m (by omega) (by omega)
    · exact StageThreeExtraQuadraticLog21.sound m (by omega) (by omega)

theorem extra_pass (d : Family) : StageThreeExtraQuadraticReplay.RowPass d := by
  cases d
  · exact StageThreeExtraQuadraticNeg11.pass (fun m hm hmax => log_sound m hm (by omega))
  · exact StageThreeExtraQuadraticPos13.pass (fun m hm hmax => log_sound m hm (by omega))
  · exact StageThreeExtraQuadraticPos17.pass (fun m hm hmax => log_sound m hm (by omega))
  · exact StageThreeExtraQuadraticPos21.pass (fun m hm hmax => log_sound m hm (by omega))

abbrev ModelPass (i : Fin 68) : Prop :=
  letI : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
  Pass (AdjoinRoot ((model i).poly ℚ)) (3/4) 4

private theorem rational_model : ModelPass 0 := by
  let _ : Fact (Irreducible ((model 0).poly ℚ)) := ⟨model_irreducible 0⟩
  let E := AdjoinRoot ((model 0).poly ℚ)
  have hn : Module.finrank ℚ E = 1 := by
    calc
      _ = ((model 0).poly ℚ).natDegree := finrank_quotient_span_eq_natDegree
      _ = (model 0).degree := ((model 0).monicDegree ℚ).natDegree_eq
      _ = 1 := by decide +kernel
  let e := AlgEquiv.ofBijective (Algebra.ofId ℚ E)
    ((Algebra.finrank_eq_one_iff_bijective_algebraMap (F := ℚ) (E := E)).mp hn)
  exact (PresentationTests.pass_congr e (3/4) 4).mp StageThreeRationalReplay.rational_pass

theorem pass (i : Fin 68) (hi : i.val < 12) : ModelPass i := by
  have small (j : Fin 12) : ModelPass ⟨j.val, j.isLt.trans (by decide)⟩ := by
    fin_cases j
    · exact rational_model
    · exact extra_pass .neg11
    · exact StageThreeQuadraticPass.neg7
    · exact StageThreeQuadraticPass.neg3
    · exact StageThreeQuadraticPass.neg8
    · exact StageThreeQuadraticPass.neg4
    · exact StageThreeQuadraticPass.pos8
    · exact StageThreeQuadraticPass.pos12
    · exact StageThreeQuadraticPass.pos5
    · exact extra_pass .pos13
    · exact extra_pass .pos17
    · exact extra_pass .pos21
  exact small ⟨i.val, hi⟩

theorem stage_of_cubics (hc : ∀ i : Fin 68, 12 ≤ i.val → ModelPass i) :
    PresentationTests.stage 3 4 := by
  apply stage_of_models
  intro i
  by_cases h : i.val < 12
  · exact pass i h
  · exact hc i (by omega)

end OMA.StageThreeNoncubic

#print axioms OMA.StageThreeNoncubic.log_sound
#print axioms OMA.StageThreeNoncubic.extra_pass
#print axioms OMA.StageThreeNoncubic.pass
#print axioms OMA.StageThreeNoncubic.stage_of_cubics
