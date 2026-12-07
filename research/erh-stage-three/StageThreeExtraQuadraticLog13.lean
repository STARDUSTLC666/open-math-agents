import StageThreeExtraQuadraticLogData

namespace OMA.StageThreeExtraQuadraticLog13
open StageThreeExtraQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (6657+i.val) = StageThreeLogs.logNat (6657+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (6689+i.val) = StageThreeLogs.logNat (6689+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (6721+i.val) = StageThreeLogs.logNat (6721+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (6753+i.val) = StageThreeLogs.logNat (6753+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (6785+i.val) = StageThreeLogs.logNat (6785+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (6817+i.val) = StageThreeLogs.logNat (6817+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (6849+i.val) = StageThreeLogs.logNat (6849+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (6881+i.val) = StageThreeLogs.logNat (6881+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (6913+i.val) = StageThreeLogs.logNat (6913+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (6945+i.val) = StageThreeLogs.logNat (6945+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (6977+i.val) = StageThreeLogs.logNat (6977+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (7009+i.val) = StageThreeLogs.logNat (7009+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (7041+i.val) = StageThreeLogs.logNat (7041+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (7073+i.val) = StageThreeLogs.logNat (7073+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (7105+i.val) = StageThreeLogs.logNat (7105+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (7137+i.val) = StageThreeLogs.logNat (7137+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 6657 ≤ m) (hi : m < 7169) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-6657)%32, by omega⟩
  let g := (m-6657)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 6657+g*32+i.val := by dsimp [g, i]; omega
  have hc : logBox m = StageThreeLogs.logNat m := by
    rw [he]
    interval_cases g
    · exact check0 i
    · exact check1 i
    · exact check2 i
    · exact check3 i
    · exact check4 i
    · exact check5 i
    · exact check6 i
    · exact check7 i
    · exact check8 i
    · exact check9 i
    · exact check10 i
    · exact check11 i
    · exact check12 i
    · exact check13 i
    · exact check14 i
    · exact check15 i
  rw [hc]
  exact StageThreeLogs.logNat_sound (by omega)

end OMA.StageThreeExtraQuadraticLog13

#print axioms OMA.StageThreeExtraQuadraticLog13.sound
