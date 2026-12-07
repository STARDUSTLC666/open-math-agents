import StageThreeQuadraticLogData

namespace OMA.StageThreeQuadraticLog6
open StageThreeQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (3073+i.val) = StageThreeLogs.logNat (3073+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (3105+i.val) = StageThreeLogs.logNat (3105+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (3137+i.val) = StageThreeLogs.logNat (3137+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (3169+i.val) = StageThreeLogs.logNat (3169+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (3201+i.val) = StageThreeLogs.logNat (3201+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (3233+i.val) = StageThreeLogs.logNat (3233+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (3265+i.val) = StageThreeLogs.logNat (3265+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (3297+i.val) = StageThreeLogs.logNat (3297+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (3329+i.val) = StageThreeLogs.logNat (3329+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (3361+i.val) = StageThreeLogs.logNat (3361+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (3393+i.val) = StageThreeLogs.logNat (3393+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (3425+i.val) = StageThreeLogs.logNat (3425+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (3457+i.val) = StageThreeLogs.logNat (3457+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (3489+i.val) = StageThreeLogs.logNat (3489+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (3521+i.val) = StageThreeLogs.logNat (3521+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (3553+i.val) = StageThreeLogs.logNat (3553+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 3073 ≤ m) (hi : m < 3585) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-3073)%32, by omega⟩
  let g := (m-3073)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 3073+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeQuadraticLog6

#print axioms OMA.StageThreeQuadraticLog6.sound
