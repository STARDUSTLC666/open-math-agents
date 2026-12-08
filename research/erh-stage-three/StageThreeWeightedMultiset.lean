import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite, executable counts of multisets with positive integral weights.
The bounded exponent vectors are the coefficients of the local Euler factor. -/
noncomputable section
namespace OMA.StageThreeWeightedMultiset

variable {α β : Type}

def weight (w : α → ℕ) (s : Multiset α) : ℕ := (s.map w).sum

@[simp] theorem weight_zero (w : α → ℕ) : weight w 0 = 0 := by simp [weight]

@[simp] theorem weight_cons (w : α → ℕ) (a : α) (s : Multiset α) :
    weight w (a ::ₘ s) = w a + weight w s := by simp [weight]

theorem weight_eq_sum_count [Fintype α] [DecidableEq α] (w : α → ℕ) (s : Multiset α) :
    weight w s = ∑ a, w a * s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [weight_cons, ih]
    simp [Multiset.count_cons, Nat.mul_add, mul_ite, Finset.sum_add_distrib, Nat.add_comm]

def countEquiv [Fintype α] [DecidableEq α] : Multiset α ≃ (α → ℕ) :=
  Multiset.toFinsupp.toEquiv.trans Finsupp.equivFunOnFinite

@[simp] theorem countEquiv_apply [Fintype α] [DecidableEq α] (s : Multiset α) (a : α) :
    countEquiv s a = s.count a := rfl

def weightEquiv [Fintype α] [DecidableEq α] (w : α → ℕ) (e : ℕ) :
    {s : Multiset α // weight w s = e} ≃ {u : α → ℕ // ∑ a, w a * u a = e} :=
  countEquiv.subtypeEquiv fun s => by rw [weight_eq_sum_count]; rfl

theorem coord_le [Fintype α] (w : α → ℕ) (hw : ∀ a, 0 < w a)
    {e : ℕ} (u : α → ℕ) (hu : ∑ a, w a * u a = e) (a : α) : u a ≤ e := by
  calc
    u a ≤ w a * u a := by simpa using Nat.mul_le_mul_right (u a) (hw a)
    _ ≤ ∑ b, w b * u b :=
      Finset.single_le_sum (f := fun b => w b * u b) (fun b _ => Nat.zero_le _) (Finset.mem_univ a)
    _ = e := hu

def boundedEquiv [Fintype α] (w : α → ℕ) (hw : ∀ a, 0 < w a) (e : ℕ) :
    {u : α → ℕ // ∑ a, w a * u a = e} ≃
      {u : α → Fin (e+1) // ∑ a, w a * (u a).val = e} where
  toFun u := ⟨fun a => ⟨u.val a, Nat.lt_succ_of_le (coord_le w hw u.val u.property a)⟩,
    u.property⟩
  invFun u := ⟨fun a => (u.val a).val, u.property⟩
  left_inv u := rfl
  right_inv u := by apply Subtype.ext; funext a; rfl

/-- The local coefficient is a finite count of bounded prime exponents. -/
def localCoeff [Fintype α] [DecidableEq α] (w : α → ℕ) (e : ℕ) : ℕ :=
  (Finset.univ.filter fun u : α → Fin (e+1) => ∑ a, w a * (u a).val = e).card

theorem card_eq_localCoeff [Fintype α] [DecidableEq α]
    (w : α → ℕ) (hw : ∀ a, 0 < w a) (e : ℕ) :
    Nat.card {s : Multiset α // weight w s = e} = localCoeff w e := by
  rw [Nat.card_congr ((weightEquiv w e).trans (boundedEquiv w hw e))]
  simp [localCoeff, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Relabeling the distinct primes preserves their weighted multiset count. -/
def mapEquiv (q : α ≃ β) (w : β → ℕ) (e : ℕ) :
    {s : Multiset α // weight (w ∘ q) s = e} ≃
      {s : Multiset β // weight w s = e} where
  toFun s := ⟨s.val.map q, by simpa [weight, Multiset.map_map] using s.property⟩
  invFun s := ⟨s.val.map q.symm, by simpa [weight, Multiset.map_map, Function.comp_def]
    using s.property⟩
  left_inv s := by apply Subtype.ext; simp [Multiset.map_map, Function.comp_def]
  right_inv s := by apply Subtype.ext; simp [Multiset.map_map]

end OMA.StageThreeWeightedMultiset

#print axioms OMA.StageThreeWeightedMultiset.weightEquiv
#print axioms OMA.StageThreeWeightedMultiset.boundedEquiv
#print axioms OMA.StageThreeWeightedMultiset.card_eq_localCoeff
#print axioms OMA.StageThreeWeightedMultiset.mapEquiv
