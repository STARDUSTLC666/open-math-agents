import StageThreeExtraQuadraticLogData

namespace OMA.StageThreeExtraQuadraticLog15
open StageThreeExtraQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (7681+i.val) = StageThreeLogs.logNat (7681+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (7713+i.val) = StageThreeLogs.logNat (7713+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (7745+i.val) = StageThreeLogs.logNat (7745+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (7777+i.val) = StageThreeLogs.logNat (7777+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (7809+i.val) = StageThreeLogs.logNat (7809+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (7841+i.val) = StageThreeLogs.logNat (7841+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (7873+i.val) = StageThreeLogs.logNat (7873+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (7905+i.val) = StageThreeLogs.logNat (7905+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (7937+i.val) = StageThreeLogs.logNat (7937+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (7969+i.val) = StageThreeLogs.logNat (7969+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (8001+i.val) = StageThreeLogs.logNat (8001+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (8033+i.val) = StageThreeLogs.logNat (8033+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (8065+i.val) = StageThreeLogs.logNat (8065+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (8097+i.val) = StageThreeLogs.logNat (8097+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (8129+i.val) = StageThreeLogs.logNat (8129+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (8161+i.val) = StageThreeLogs.logNat (8161+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 7681 ≤ m) (hi : m < 8193) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-7681)%32, by omega⟩
  let g := (m-7681)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 7681+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeExtraQuadraticLog15

#print axioms OMA.StageThreeExtraQuadraticLog15.sound
