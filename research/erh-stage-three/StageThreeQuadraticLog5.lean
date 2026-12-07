import StageThreeQuadraticLogData

namespace OMA.StageThreeQuadraticLog5
open StageThreeQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (2561+i.val) = StageThreeLogs.logNat (2561+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (2593+i.val) = StageThreeLogs.logNat (2593+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (2625+i.val) = StageThreeLogs.logNat (2625+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (2657+i.val) = StageThreeLogs.logNat (2657+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (2689+i.val) = StageThreeLogs.logNat (2689+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (2721+i.val) = StageThreeLogs.logNat (2721+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (2753+i.val) = StageThreeLogs.logNat (2753+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (2785+i.val) = StageThreeLogs.logNat (2785+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (2817+i.val) = StageThreeLogs.logNat (2817+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (2849+i.val) = StageThreeLogs.logNat (2849+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (2881+i.val) = StageThreeLogs.logNat (2881+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (2913+i.val) = StageThreeLogs.logNat (2913+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (2945+i.val) = StageThreeLogs.logNat (2945+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (2977+i.val) = StageThreeLogs.logNat (2977+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (3009+i.val) = StageThreeLogs.logNat (3009+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (3041+i.val) = StageThreeLogs.logNat (3041+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 2561 ≤ m) (hi : m < 3073) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-2561)%32, by omega⟩
  let g := (m-2561)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 2561+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeQuadraticLog5

#print axioms OMA.StageThreeQuadraticLog5.sound
