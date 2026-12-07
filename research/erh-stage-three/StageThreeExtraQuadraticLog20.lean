import StageThreeExtraQuadraticLogData

namespace OMA.StageThreeExtraQuadraticLog20
open StageThreeExtraQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (10241+i.val) = StageThreeLogs.logNat (10241+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (10273+i.val) = StageThreeLogs.logNat (10273+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (10305+i.val) = StageThreeLogs.logNat (10305+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (10337+i.val) = StageThreeLogs.logNat (10337+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (10369+i.val) = StageThreeLogs.logNat (10369+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (10401+i.val) = StageThreeLogs.logNat (10401+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (10433+i.val) = StageThreeLogs.logNat (10433+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (10465+i.val) = StageThreeLogs.logNat (10465+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (10497+i.val) = StageThreeLogs.logNat (10497+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (10529+i.val) = StageThreeLogs.logNat (10529+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (10561+i.val) = StageThreeLogs.logNat (10561+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (10593+i.val) = StageThreeLogs.logNat (10593+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (10625+i.val) = StageThreeLogs.logNat (10625+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (10657+i.val) = StageThreeLogs.logNat (10657+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (10689+i.val) = StageThreeLogs.logNat (10689+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (10721+i.val) = StageThreeLogs.logNat (10721+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 10241 ≤ m) (hi : m < 10753) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-10241)%32, by omega⟩
  let g := (m-10241)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 10241+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeExtraQuadraticLog20

#print axioms OMA.StageThreeExtraQuadraticLog20.sound
