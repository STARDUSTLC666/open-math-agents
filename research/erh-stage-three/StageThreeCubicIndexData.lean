import StageThreeCubicOrderMatrix

/-! Kernel checked characteristic-coefficient obstruction tables for the
displayed cubic power orders. These tests refer to integer matrices only. -/
namespace OMA.StageThreeCubicIndexData

open StageThreeCoverage StageThreeCubicDiscriminant StageThreeCubicOrderMatrix

def ResidueTest (i : Fin 68) (p : ℕ) : Prop :=
  ∀ u v w : Fin p,
    let M := mat (model i) (u.val : ℤ) (v.val : ℤ) (w.val : ℤ)
    (p : ℤ) ∣ M.trace → (p : ℤ)^2 ∣ second M → (p : ℤ)^3 ∣ M.det →
      u.val = 0 ∧ v.val = 0 ∧ w.val = 0

instance (i : Fin 68) (p : ℕ) : Decidable (ResidueTest i p) := by
  unfold ResidueTest
  infer_instance

private theorem disc_bounds (j : Fin 56) :
    let i : Fin 68 := ⟨j.val+12, by omega⟩
    0 < (discValue (model i)).natAbs ∧ (discValue (model i)).natAbs ≤ 823 := by
  revert j
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem checked : ∀ (j : Fin 56) (p : Fin 29),
    let i : Fin 68 := ⟨j.val+12, by omega⟩
    p.val.Prime → p.val^2 ∣ (discValue (model i)).natAbs → ResidueTest i p.val := by
  decide +kernel

theorem residue_test (i : Fin 68) (hi : 12 ≤ i.val) (p : ℕ) (hp : p.Prime)
    (hd : p^2 ∣ (discValue (model i)).natAbs) : ResidueTest i p := by
  let j : Fin 56 := ⟨i.val-12, by omega⟩
  have hj : (⟨j.val+12, by omega⟩ : Fin 68) = i := Fin.ext (by dsimp [j]; omega)
  have hbound := disc_bounds j
  rw [hj] at hbound
  have hle : p^2 ≤ 823 := (Nat.le_of_dvd hbound.1 hd).trans hbound.2
  have hlt : p < 29 := by nlinarith
  have h := checked j ⟨p, hlt⟩
  dsimp only at h
  rw [hj] at h
  exact h hp hd

end OMA.StageThreeCubicIndexData

#print axioms OMA.StageThreeCubicIndexData.residue_test
