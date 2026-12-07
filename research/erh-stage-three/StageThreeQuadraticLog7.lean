import StageThreeQuadraticLogData

namespace OMA.StageThreeQuadraticLog7
open StageThreeQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (3585+i.val) = StageThreeLogs.logNat (3585+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (3617+i.val) = StageThreeLogs.logNat (3617+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (3649+i.val) = StageThreeLogs.logNat (3649+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (3681+i.val) = StageThreeLogs.logNat (3681+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (3713+i.val) = StageThreeLogs.logNat (3713+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (3745+i.val) = StageThreeLogs.logNat (3745+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (3777+i.val) = StageThreeLogs.logNat (3777+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (3809+i.val) = StageThreeLogs.logNat (3809+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (3841+i.val) = StageThreeLogs.logNat (3841+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (3873+i.val) = StageThreeLogs.logNat (3873+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (3905+i.val) = StageThreeLogs.logNat (3905+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (3937+i.val) = StageThreeLogs.logNat (3937+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (3969+i.val) = StageThreeLogs.logNat (3969+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (4001+i.val) = StageThreeLogs.logNat (4001+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (4033+i.val) = StageThreeLogs.logNat (4033+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (4065+i.val) = StageThreeLogs.logNat (4065+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 3585 ≤ m) (hi : m < 4097) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-3585)%32, by omega⟩
  let g := (m-3585)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 3585+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeQuadraticLog7

#print axioms OMA.StageThreeQuadraticLog7.sound
