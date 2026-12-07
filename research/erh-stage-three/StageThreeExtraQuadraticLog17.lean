import StageThreeExtraQuadraticLogData

namespace OMA.StageThreeExtraQuadraticLog17
open StageThreeExtraQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (8705+i.val) = StageThreeLogs.logNat (8705+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (8737+i.val) = StageThreeLogs.logNat (8737+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (8769+i.val) = StageThreeLogs.logNat (8769+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (8801+i.val) = StageThreeLogs.logNat (8801+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (8833+i.val) = StageThreeLogs.logNat (8833+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (8865+i.val) = StageThreeLogs.logNat (8865+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (8897+i.val) = StageThreeLogs.logNat (8897+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (8929+i.val) = StageThreeLogs.logNat (8929+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (8961+i.val) = StageThreeLogs.logNat (8961+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (8993+i.val) = StageThreeLogs.logNat (8993+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (9025+i.val) = StageThreeLogs.logNat (9025+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (9057+i.val) = StageThreeLogs.logNat (9057+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (9089+i.val) = StageThreeLogs.logNat (9089+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (9121+i.val) = StageThreeLogs.logNat (9121+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (9153+i.val) = StageThreeLogs.logNat (9153+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (9185+i.val) = StageThreeLogs.logNat (9185+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 8705 ≤ m) (hi : m < 9217) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-8705)%32, by omega⟩
  let g := (m-8705)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 8705+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeExtraQuadraticLog17

#print axioms OMA.StageThreeExtraQuadraticLog17.sound
