import StageThreeQuadraticLogData

namespace OMA.StageThreeQuadraticLog11
open StageThreeQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (5633+i.val) = StageThreeLogs.logNat (5633+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (5665+i.val) = StageThreeLogs.logNat (5665+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (5697+i.val) = StageThreeLogs.logNat (5697+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (5729+i.val) = StageThreeLogs.logNat (5729+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (5761+i.val) = StageThreeLogs.logNat (5761+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (5793+i.val) = StageThreeLogs.logNat (5793+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (5825+i.val) = StageThreeLogs.logNat (5825+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (5857+i.val) = StageThreeLogs.logNat (5857+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (5889+i.val) = StageThreeLogs.logNat (5889+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (5921+i.val) = StageThreeLogs.logNat (5921+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (5953+i.val) = StageThreeLogs.logNat (5953+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (5985+i.val) = StageThreeLogs.logNat (5985+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (6017+i.val) = StageThreeLogs.logNat (6017+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (6049+i.val) = StageThreeLogs.logNat (6049+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (6081+i.val) = StageThreeLogs.logNat (6081+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (6113+i.val) = StageThreeLogs.logNat (6113+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 5633 ≤ m) (hi : m < 6145) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-5633)%32, by omega⟩
  let g := (m-5633)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 5633+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeQuadraticLog11

#print axioms OMA.StageThreeQuadraticLog11.sound
