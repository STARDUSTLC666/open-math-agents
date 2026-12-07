import StageThreeExtraQuadraticLogData

namespace OMA.StageThreeExtraQuadraticLog14
open StageThreeExtraQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (7169+i.val) = StageThreeLogs.logNat (7169+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (7201+i.val) = StageThreeLogs.logNat (7201+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (7233+i.val) = StageThreeLogs.logNat (7233+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (7265+i.val) = StageThreeLogs.logNat (7265+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (7297+i.val) = StageThreeLogs.logNat (7297+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (7329+i.val) = StageThreeLogs.logNat (7329+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (7361+i.val) = StageThreeLogs.logNat (7361+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (7393+i.val) = StageThreeLogs.logNat (7393+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (7425+i.val) = StageThreeLogs.logNat (7425+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (7457+i.val) = StageThreeLogs.logNat (7457+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (7489+i.val) = StageThreeLogs.logNat (7489+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (7521+i.val) = StageThreeLogs.logNat (7521+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (7553+i.val) = StageThreeLogs.logNat (7553+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (7585+i.val) = StageThreeLogs.logNat (7585+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (7617+i.val) = StageThreeLogs.logNat (7617+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (7649+i.val) = StageThreeLogs.logNat (7649+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 7169 ≤ m) (hi : m < 7681) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-7169)%32, by omega⟩
  let g := (m-7169)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 7169+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeExtraQuadraticLog14

#print axioms OMA.StageThreeExtraQuadraticLog14.sound
