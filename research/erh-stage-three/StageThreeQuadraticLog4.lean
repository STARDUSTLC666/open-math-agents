import StageThreeQuadraticLogData

namespace OMA.StageThreeQuadraticLog4
open StageThreeQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (2049+i.val) = StageThreeLogs.logNat (2049+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (2081+i.val) = StageThreeLogs.logNat (2081+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (2113+i.val) = StageThreeLogs.logNat (2113+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (2145+i.val) = StageThreeLogs.logNat (2145+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (2177+i.val) = StageThreeLogs.logNat (2177+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (2209+i.val) = StageThreeLogs.logNat (2209+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (2241+i.val) = StageThreeLogs.logNat (2241+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (2273+i.val) = StageThreeLogs.logNat (2273+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (2305+i.val) = StageThreeLogs.logNat (2305+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (2337+i.val) = StageThreeLogs.logNat (2337+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (2369+i.val) = StageThreeLogs.logNat (2369+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (2401+i.val) = StageThreeLogs.logNat (2401+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (2433+i.val) = StageThreeLogs.logNat (2433+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (2465+i.val) = StageThreeLogs.logNat (2465+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (2497+i.val) = StageThreeLogs.logNat (2497+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (2529+i.val) = StageThreeLogs.logNat (2529+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 2049 ≤ m) (hi : m < 2561) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-2049)%32, by omega⟩
  let g := (m-2049)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 2049+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeQuadraticLog4

#print axioms OMA.StageThreeQuadraticLog4.sound
