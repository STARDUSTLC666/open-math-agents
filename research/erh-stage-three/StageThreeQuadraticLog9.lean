import StageThreeQuadraticLogData

namespace OMA.StageThreeQuadraticLog9
open StageThreeQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (4609+i.val) = StageThreeLogs.logNat (4609+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (4641+i.val) = StageThreeLogs.logNat (4641+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (4673+i.val) = StageThreeLogs.logNat (4673+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (4705+i.val) = StageThreeLogs.logNat (4705+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (4737+i.val) = StageThreeLogs.logNat (4737+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (4769+i.val) = StageThreeLogs.logNat (4769+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (4801+i.val) = StageThreeLogs.logNat (4801+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (4833+i.val) = StageThreeLogs.logNat (4833+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (4865+i.val) = StageThreeLogs.logNat (4865+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (4897+i.val) = StageThreeLogs.logNat (4897+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (4929+i.val) = StageThreeLogs.logNat (4929+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (4961+i.val) = StageThreeLogs.logNat (4961+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (4993+i.val) = StageThreeLogs.logNat (4993+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (5025+i.val) = StageThreeLogs.logNat (5025+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (5057+i.val) = StageThreeLogs.logNat (5057+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (5089+i.val) = StageThreeLogs.logNat (5089+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 4609 ≤ m) (hi : m < 5121) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-4609)%32, by omega⟩
  let g := (m-4609)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 4609+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeQuadraticLog9

#print axioms OMA.StageThreeQuadraticLog9.sound
