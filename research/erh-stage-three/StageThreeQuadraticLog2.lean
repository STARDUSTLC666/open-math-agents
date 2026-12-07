import StageThreeQuadraticLogData

namespace OMA.StageThreeQuadraticLog2
open StageThreeQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (1025+i.val) = StageThreeLogs.logNat (1025+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (1057+i.val) = StageThreeLogs.logNat (1057+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (1089+i.val) = StageThreeLogs.logNat (1089+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (1121+i.val) = StageThreeLogs.logNat (1121+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (1153+i.val) = StageThreeLogs.logNat (1153+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (1185+i.val) = StageThreeLogs.logNat (1185+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (1217+i.val) = StageThreeLogs.logNat (1217+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (1249+i.val) = StageThreeLogs.logNat (1249+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (1281+i.val) = StageThreeLogs.logNat (1281+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (1313+i.val) = StageThreeLogs.logNat (1313+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (1345+i.val) = StageThreeLogs.logNat (1345+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (1377+i.val) = StageThreeLogs.logNat (1377+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (1409+i.val) = StageThreeLogs.logNat (1409+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (1441+i.val) = StageThreeLogs.logNat (1441+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (1473+i.val) = StageThreeLogs.logNat (1473+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (1505+i.val) = StageThreeLogs.logNat (1505+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 1025 ≤ m) (hi : m < 1537) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-1025)%32, by omega⟩
  let g := (m-1025)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 1025+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeQuadraticLog2

#print axioms OMA.StageThreeQuadraticLog2.sound
