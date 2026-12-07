import StageThreeQuadraticLogData

namespace OMA.StageThreeQuadraticLog12
open StageThreeQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (6145+i.val) = StageThreeLogs.logNat (6145+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (6177+i.val) = StageThreeLogs.logNat (6177+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (6209+i.val) = StageThreeLogs.logNat (6209+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (6241+i.val) = StageThreeLogs.logNat (6241+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (6273+i.val) = StageThreeLogs.logNat (6273+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (6305+i.val) = StageThreeLogs.logNat (6305+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (6337+i.val) = StageThreeLogs.logNat (6337+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (6369+i.val) = StageThreeLogs.logNat (6369+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (6401+i.val) = StageThreeLogs.logNat (6401+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (6433+i.val) = StageThreeLogs.logNat (6433+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (6465+i.val) = StageThreeLogs.logNat (6465+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (6497+i.val) = StageThreeLogs.logNat (6497+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (6529+i.val) = StageThreeLogs.logNat (6529+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (6561+i.val) = StageThreeLogs.logNat (6561+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (6593+i.val) = StageThreeLogs.logNat (6593+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (6625+i.val) = StageThreeLogs.logNat (6625+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 6145 ≤ m) (hi : m < 6657) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-6145)%32, by omega⟩
  let g := (m-6145)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 6145+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeQuadraticLog12

#print axioms OMA.StageThreeQuadraticLog12.sound
