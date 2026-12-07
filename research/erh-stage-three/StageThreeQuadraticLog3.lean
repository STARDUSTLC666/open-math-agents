import StageThreeQuadraticLogData

namespace OMA.StageThreeQuadraticLog3
open StageThreeQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (1537+i.val) = StageThreeLogs.logNat (1537+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (1569+i.val) = StageThreeLogs.logNat (1569+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (1601+i.val) = StageThreeLogs.logNat (1601+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (1633+i.val) = StageThreeLogs.logNat (1633+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (1665+i.val) = StageThreeLogs.logNat (1665+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (1697+i.val) = StageThreeLogs.logNat (1697+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (1729+i.val) = StageThreeLogs.logNat (1729+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (1761+i.val) = StageThreeLogs.logNat (1761+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (1793+i.val) = StageThreeLogs.logNat (1793+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (1825+i.val) = StageThreeLogs.logNat (1825+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (1857+i.val) = StageThreeLogs.logNat (1857+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (1889+i.val) = StageThreeLogs.logNat (1889+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (1921+i.val) = StageThreeLogs.logNat (1921+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (1953+i.val) = StageThreeLogs.logNat (1953+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (1985+i.val) = StageThreeLogs.logNat (1985+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (2017+i.val) = StageThreeLogs.logNat (2017+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 1537 ≤ m) (hi : m < 2049) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-1537)%32, by omega⟩
  let g := (m-1537)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 1537+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeQuadraticLog3

#print axioms OMA.StageThreeQuadraticLog3.sound
