import StageThreeExtraQuadraticLogData

namespace OMA.StageThreeExtraQuadraticLog21
open StageThreeExtraQuadraticLogData

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem check0 : ∀ i : Fin 32,
    logBox (10753+i.val) = StageThreeLogs.logNat (10753+i.val) := by decide +kernel

private theorem check1 : ∀ i : Fin 32,
    logBox (10785+i.val) = StageThreeLogs.logNat (10785+i.val) := by decide +kernel

private theorem check2 : ∀ i : Fin 32,
    logBox (10817+i.val) = StageThreeLogs.logNat (10817+i.val) := by decide +kernel

private theorem check3 : ∀ i : Fin 32,
    logBox (10849+i.val) = StageThreeLogs.logNat (10849+i.val) := by decide +kernel

private theorem check4 : ∀ i : Fin 32,
    logBox (10881+i.val) = StageThreeLogs.logNat (10881+i.val) := by decide +kernel

private theorem check5 : ∀ i : Fin 32,
    logBox (10913+i.val) = StageThreeLogs.logNat (10913+i.val) := by decide +kernel

private theorem check6 : ∀ i : Fin 32,
    logBox (10945+i.val) = StageThreeLogs.logNat (10945+i.val) := by decide +kernel

private theorem check7 : ∀ i : Fin 32,
    logBox (10977+i.val) = StageThreeLogs.logNat (10977+i.val) := by decide +kernel

private theorem check8 : ∀ i : Fin 32,
    logBox (11009+i.val) = StageThreeLogs.logNat (11009+i.val) := by decide +kernel

private theorem check9 : ∀ i : Fin 32,
    logBox (11041+i.val) = StageThreeLogs.logNat (11041+i.val) := by decide +kernel

private theorem check10 : ∀ i : Fin 32,
    logBox (11073+i.val) = StageThreeLogs.logNat (11073+i.val) := by decide +kernel

private theorem check11 : ∀ i : Fin 32,
    logBox (11105+i.val) = StageThreeLogs.logNat (11105+i.val) := by decide +kernel

private theorem check12 : ∀ i : Fin 32,
    logBox (11137+i.val) = StageThreeLogs.logNat (11137+i.val) := by decide +kernel

private theorem check13 : ∀ i : Fin 32,
    logBox (11169+i.val) = StageThreeLogs.logNat (11169+i.val) := by decide +kernel

private theorem check14 : ∀ i : Fin 32,
    logBox (11201+i.val) = StageThreeLogs.logNat (11201+i.val) := by decide +kernel

private theorem check15 : ∀ i : Fin 32,
    logBox (11233+i.val) = StageThreeLogs.logNat (11233+i.val) := by decide +kernel

theorem sound (m : ℕ) (lo : 10753 ≤ m) (hi : m < 11265) :
    StageThreeFixed.Contains (logBox m) (Real.log m) := by
  let i : Fin 32 := ⟨(m-10753)%32, by omega⟩
  let g := (m-10753)/32
  have hg : g < 16 := by dsimp [g]; omega
  have he : m = 10753+g*32+i.val := by dsimp [g, i]; omega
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

end OMA.StageThreeExtraQuadraticLog21

#print axioms OMA.StageThreeExtraQuadraticLog21.sound
