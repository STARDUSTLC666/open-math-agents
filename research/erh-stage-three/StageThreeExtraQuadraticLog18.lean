import StageThreeExtraQuadraticLogData

namespace OMA.StageThreeExtraQuadraticLog18
open StageThreeExtraQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (9217+i.val) = StageThreeLogs.logNat (9217+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (9249+i.val) = StageThreeLogs.logNat (9249+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (9281+i.val) = StageThreeLogs.logNat (9281+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (9313+i.val) = StageThreeLogs.logNat (9313+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (9345+i.val) = StageThreeLogs.logNat (9345+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (9377+i.val) = StageThreeLogs.logNat (9377+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (9409+i.val) = StageThreeLogs.logNat (9409+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (9441+i.val) = StageThreeLogs.logNat (9441+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (9473+i.val) = StageThreeLogs.logNat (9473+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (9505+i.val) = StageThreeLogs.logNat (9505+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (9537+i.val) = StageThreeLogs.logNat (9537+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (9569+i.val) = StageThreeLogs.logNat (9569+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (9601+i.val) = StageThreeLogs.logNat (9601+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (9633+i.val) = StageThreeLogs.logNat (9633+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (9665+i.val) = StageThreeLogs.logNat (9665+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (9697+i.val) = StageThreeLogs.logNat (9697+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 9217 ≤ m) (hi : m < 9729) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-9217)%32, by omega⟩
  let g := (m-9217)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 9217+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeExtraQuadraticLog18

#print axioms OMA.StageThreeExtraQuadraticLog18.sound
