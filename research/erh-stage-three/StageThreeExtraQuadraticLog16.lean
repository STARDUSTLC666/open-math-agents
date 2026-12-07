import StageThreeExtraQuadraticLogData

namespace OMA.StageThreeExtraQuadraticLog16
open StageThreeExtraQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (8193+i.val) = StageThreeLogs.logNat (8193+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (8225+i.val) = StageThreeLogs.logNat (8225+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (8257+i.val) = StageThreeLogs.logNat (8257+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (8289+i.val) = StageThreeLogs.logNat (8289+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (8321+i.val) = StageThreeLogs.logNat (8321+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (8353+i.val) = StageThreeLogs.logNat (8353+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (8385+i.val) = StageThreeLogs.logNat (8385+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (8417+i.val) = StageThreeLogs.logNat (8417+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (8449+i.val) = StageThreeLogs.logNat (8449+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (8481+i.val) = StageThreeLogs.logNat (8481+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (8513+i.val) = StageThreeLogs.logNat (8513+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (8545+i.val) = StageThreeLogs.logNat (8545+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (8577+i.val) = StageThreeLogs.logNat (8577+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (8609+i.val) = StageThreeLogs.logNat (8609+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (8641+i.val) = StageThreeLogs.logNat (8641+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (8673+i.val) = StageThreeLogs.logNat (8673+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 8193 ≤ m) (hi : m < 8705) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-8193)%32, by omega⟩
  let g := (m-8193)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 8193+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeExtraQuadraticLog16

#print axioms OMA.StageThreeExtraQuadraticLog16.sound
