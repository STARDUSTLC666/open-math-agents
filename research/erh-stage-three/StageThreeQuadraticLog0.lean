import StageThreeQuadraticLogData

namespace OMA.StageThreeQuadraticLog0
open StageThreeQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (1+i.val) = StageThreeLogs.logNat (1+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (33+i.val) = StageThreeLogs.logNat (33+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (65+i.val) = StageThreeLogs.logNat (65+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (97+i.val) = StageThreeLogs.logNat (97+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (129+i.val) = StageThreeLogs.logNat (129+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (161+i.val) = StageThreeLogs.logNat (161+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (193+i.val) = StageThreeLogs.logNat (193+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (225+i.val) = StageThreeLogs.logNat (225+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (257+i.val) = StageThreeLogs.logNat (257+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (289+i.val) = StageThreeLogs.logNat (289+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (321+i.val) = StageThreeLogs.logNat (321+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (353+i.val) = StageThreeLogs.logNat (353+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (385+i.val) = StageThreeLogs.logNat (385+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (417+i.val) = StageThreeLogs.logNat (417+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (449+i.val) = StageThreeLogs.logNat (449+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (481+i.val) = StageThreeLogs.logNat (481+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 1 ≤ m) (hi : m < 513) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-1)%32, by omega⟩
  let g := (m-1)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 1+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeQuadraticLog0

#print axioms OMA.StageThreeQuadraticLog0.sound
