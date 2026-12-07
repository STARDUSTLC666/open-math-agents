import StageThreeExtraQuadraticLogData

namespace OMA.StageThreeExtraQuadraticLog19
open StageThreeExtraQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (9729+i.val) = StageThreeLogs.logNat (9729+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (9761+i.val) = StageThreeLogs.logNat (9761+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (9793+i.val) = StageThreeLogs.logNat (9793+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (9825+i.val) = StageThreeLogs.logNat (9825+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (9857+i.val) = StageThreeLogs.logNat (9857+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (9889+i.val) = StageThreeLogs.logNat (9889+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (9921+i.val) = StageThreeLogs.logNat (9921+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (9953+i.val) = StageThreeLogs.logNat (9953+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (9985+i.val) = StageThreeLogs.logNat (9985+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (10017+i.val) = StageThreeLogs.logNat (10017+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (10049+i.val) = StageThreeLogs.logNat (10049+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (10081+i.val) = StageThreeLogs.logNat (10081+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (10113+i.val) = StageThreeLogs.logNat (10113+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (10145+i.val) = StageThreeLogs.logNat (10145+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (10177+i.val) = StageThreeLogs.logNat (10177+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (10209+i.val) = StageThreeLogs.logNat (10209+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 9729 ≤ m) (hi : m < 10241) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-9729)%32, by omega⟩
  let g := (m-9729)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 9729+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeExtraQuadraticLog19

#print axioms OMA.StageThreeExtraQuadraticLog19.sound
