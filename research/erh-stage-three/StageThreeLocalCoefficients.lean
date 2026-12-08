import StageThreeWeightedMultiset
import Mathlib.Data.Sym.NatCard
import Mathlib.Tactic

/-! Exact coefficients for the mixed cubic splitting type. -/
noncomputable section
namespace OMA.StageThreeLocalCoefficients

open StageThreeWeightedMultiset

def mixedWeight (j : Fin 2) : ℕ := if j = 0 then 1 else 2

private theorem mixed_sum (u : Fin 2 → ℕ) :
    (∑ j, mixedWeight j * u j) = u 0 + 2 * u 1 := by
  simp [Fin.sum_univ_two, mixedWeight]

/-- The number of degree-two prime factors ranges from zero through `e/2`;
the remaining exponent belongs to the unique degree-one prime. -/
def mixedVectorsEquiv (e : ℕ) :
    {u : Fin 2 → ℕ // ∑ j, mixedWeight j * u j = e} ≃ Fin (e/2+1) where
  toFun u := ⟨u.val 1, by have h := u.property; rw [mixed_sum] at h; omega⟩
  invFun b := ⟨fun j => if j = 0 then e - 2*b.val else b.val, by
    rw [mixed_sum]
    have hb := b.isLt
    simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    omega⟩
  left_inv u := by
    apply Subtype.ext
    funext j
    have h := u.property
    rw [mixed_sum] at h
    change (if j = 0 then e - 2 * u.val 1 else u.val 1) = u.val j
    fin_cases j
    · change e - 2 * u.val 1 = u.val 0
      omega
    · change u.val 1 = u.val 1
      rfl
  right_inv b := by apply Fin.ext; simp

theorem mixed_localCoeff (e : ℕ) : localCoeff mixedWeight e = e/2+1 := by
  have hw (j : Fin 2) : 0 < mixedWeight j := by fin_cases j <;> decide
  calc
    localCoeff mixedWeight e =
        Nat.card {s : Multiset (Fin 2) // weight mixedWeight s = e} :=
      (card_eq_localCoeff mixedWeight hw e).symm
    _ = Nat.card {u : Fin 2 → ℕ // ∑ j, mixedWeight j * u j = e} :=
      Nat.card_congr (weightEquiv mixedWeight e)
    _ = Nat.card (Fin (e/2+1)) := Nat.card_congr (mixedVectorsEquiv e)
    _ = e/2+1 := Nat.card_fin _

theorem ones_localCoeff (r e : ℕ) :
    localCoeff (fun _ : Fin r => 1) e = Nat.multichoose r e := by
  rw [← card_eq_localCoeff (fun _ : Fin r => 1) (by intro j; decide) e]
  have h : (fun s : Multiset (Fin r) => weight (fun _ => 1) s) = Multiset.card := by
    funext s
    simp [weight]
  simp only [h]
  exact (Sym.natCard_sym_eq_multichoose (Fin r) e).trans (by rw [Nat.card_fin])

end OMA.StageThreeLocalCoefficients

#print axioms OMA.StageThreeLocalCoefficients.mixedVectorsEquiv
#print axioms OMA.StageThreeLocalCoefficients.mixed_localCoeff
#print axioms OMA.StageThreeLocalCoefficients.ones_localCoeff
