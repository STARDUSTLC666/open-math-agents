import StageThreeQuadraticLogData

namespace OMA.StageThreeQuadraticLog1
open StageThreeQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (513+i.val) = StageThreeLogs.logNat (513+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (545+i.val) = StageThreeLogs.logNat (545+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (577+i.val) = StageThreeLogs.logNat (577+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (609+i.val) = StageThreeLogs.logNat (609+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (641+i.val) = StageThreeLogs.logNat (641+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (673+i.val) = StageThreeLogs.logNat (673+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (705+i.val) = StageThreeLogs.logNat (705+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (737+i.val) = StageThreeLogs.logNat (737+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (769+i.val) = StageThreeLogs.logNat (769+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (801+i.val) = StageThreeLogs.logNat (801+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (833+i.val) = StageThreeLogs.logNat (833+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (865+i.val) = StageThreeLogs.logNat (865+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (897+i.val) = StageThreeLogs.logNat (897+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (929+i.val) = StageThreeLogs.logNat (929+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (961+i.val) = StageThreeLogs.logNat (961+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (993+i.val) = StageThreeLogs.logNat (993+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 513 ≤ m) (hi : m < 1025) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-513)%32, by omega⟩
  let g := (m-513)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 513+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeQuadraticLog1

#print axioms OMA.StageThreeQuadraticLog1.sound
