import StageThreeQuadraticLogData

namespace OMA.StageThreeQuadraticLog8
open StageThreeQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (4097+i.val) = StageThreeLogs.logNat (4097+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (4129+i.val) = StageThreeLogs.logNat (4129+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (4161+i.val) = StageThreeLogs.logNat (4161+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (4193+i.val) = StageThreeLogs.logNat (4193+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (4225+i.val) = StageThreeLogs.logNat (4225+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (4257+i.val) = StageThreeLogs.logNat (4257+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (4289+i.val) = StageThreeLogs.logNat (4289+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (4321+i.val) = StageThreeLogs.logNat (4321+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (4353+i.val) = StageThreeLogs.logNat (4353+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (4385+i.val) = StageThreeLogs.logNat (4385+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (4417+i.val) = StageThreeLogs.logNat (4417+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (4449+i.val) = StageThreeLogs.logNat (4449+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (4481+i.val) = StageThreeLogs.logNat (4481+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (4513+i.val) = StageThreeLogs.logNat (4513+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (4545+i.val) = StageThreeLogs.logNat (4545+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (4577+i.val) = StageThreeLogs.logNat (4577+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 4097 ≤ m) (hi : m < 4609) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-4097)%32, by omega⟩
  let g := (m-4097)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 4097+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeQuadraticLog8

#print axioms OMA.StageThreeQuadraticLog8.sound
