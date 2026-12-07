import StageThreeQuadraticLog0
import StageThreeQuadraticLog1
import StageThreeQuadraticLog2
import StageThreeQuadraticLog3
import StageThreeQuadraticLog4
import StageThreeQuadraticLog5
import StageThreeQuadraticLog6
import StageThreeQuadraticLog7
import StageThreeQuadraticLog8
import StageThreeQuadraticLog9
import StageThreeQuadraticLog10
import StageThreeQuadraticLog11
import StageThreeQuadraticLog12
import StageThreeQuadraticNeg3
import StageThreeQuadraticNeg4
import StageThreeQuadraticPos5
import StageThreeQuadraticNeg7
import StageThreeQuadraticNeg8
import StageThreeQuadraticPos8
import StageThreeQuadraticPos12

/-! Unconditional radius-three-quarters tests for the seven inherited quadratic rows. -/
noncomputable section
namespace OMA.StageThreeQuadraticPass
open StageThreeQuadraticLogData StageThreeQuadraticReplay

theorem log_sound (m : ℕ) (hm : 0 < m) (hmax : m ≤ 6656) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let g := (m-1)/512
  have hg : g < 13 := by dsimp [g]; omega
  have hlo : g*512+1 ≤ m := by dsimp [g]; omega
  have hhi : m < (g+1)*512+1 := by dsimp [g]; omega
  interval_cases g
  · exact StageThreeQuadraticLog0.sound m (by omega) (by omega)
  · exact StageThreeQuadraticLog1.sound m (by omega) (by omega)
  · exact StageThreeQuadraticLog2.sound m (by omega) (by omega)
  · exact StageThreeQuadraticLog3.sound m (by omega) (by omega)
  · exact StageThreeQuadraticLog4.sound m (by omega) (by omega)
  · exact StageThreeQuadraticLog5.sound m (by omega) (by omega)
  · exact StageThreeQuadraticLog6.sound m (by omega) (by omega)
  · exact StageThreeQuadraticLog7.sound m (by omega) (by omega)
  · exact StageThreeQuadraticLog8.sound m (by omega) (by omega)
  · exact StageThreeQuadraticLog9.sound m (by omega) (by omega)
  · exact StageThreeQuadraticLog10.sound m (by omega) (by omega)
  · exact StageThreeQuadraticLog11.sound m (by omega) (by omega)
  · exact StageThreeQuadraticLog12.sound m (by omega) (by omega)

theorem neg3 : RowPass .neg3 :=
  StageThreeQuadraticNeg3.pass StageThreeRationalReplay.inputs_sound (fun m hm hmax => log_sound m hm (by omega))

theorem neg4 : RowPass .neg4 :=
  StageThreeQuadraticNeg4.pass StageThreeRationalReplay.inputs_sound (fun m hm hmax => log_sound m hm (by omega))

theorem pos5 : RowPass .pos5 :=
  StageThreeQuadraticPos5.pass StageThreeRationalReplay.inputs_sound (fun m hm hmax => log_sound m hm (by omega))

theorem neg7 : RowPass .neg7 :=
  StageThreeQuadraticNeg7.pass StageThreeRationalReplay.inputs_sound (fun m hm hmax => log_sound m hm (by omega))

theorem neg8 : RowPass .neg8 :=
  StageThreeQuadraticNeg8.pass StageThreeRationalReplay.inputs_sound (fun m hm hmax => log_sound m hm (by omega))

theorem pos8 : RowPass .pos8 :=
  StageThreeQuadraticPos8.pass StageThreeRationalReplay.inputs_sound (fun m hm hmax => log_sound m hm (by omega))

theorem pos12 : RowPass .pos12 :=
  StageThreeQuadraticPos12.pass StageThreeRationalReplay.inputs_sound (fun m hm hmax => log_sound m hm (by omega))

theorem seven_pass (d : StageTwoRows.Model) (hd : d ≠ .rat) : RowPass d := by
  cases d with
  | rat => exact (hd rfl).elim
  | neg3 => exact neg3
  | neg4 => exact neg4
  | pos5 => exact pos5
  | neg7 => exact neg7
  | neg8 => exact neg8
  | pos8 => exact pos8
  | pos12 => exact pos12

end OMA.StageThreeQuadraticPass

#print axioms OMA.StageThreeQuadraticPass.log_sound
#print axioms OMA.StageThreeQuadraticPass.neg3
#print axioms OMA.StageThreeQuadraticPass.neg4
#print axioms OMA.StageThreeQuadraticPass.pos5
#print axioms OMA.StageThreeQuadraticPass.neg7
#print axioms OMA.StageThreeQuadraticPass.neg8
#print axioms OMA.StageThreeQuadraticPass.pos8
#print axioms OMA.StageThreeQuadraticPass.pos12
#print axioms OMA.StageThreeQuadraticPass.seven_pass
