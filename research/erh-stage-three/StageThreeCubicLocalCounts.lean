import StageThreeCubicOrders
import StageThreeLocalIdealCount
import StageThreeLocalCoefficients

/-! Exact finite local coefficient formulas for all 56 cubic representatives. -/
noncomputable section
namespace OMA.StageThreeCubicLocalCounts

open Polynomial NumberField Ideal StageTwoIdealCount StageTwoPrimePower
open StageThreeCoverage
open StageThreeCubicSquarefreeOrders (K theta)
open StageThreeWeightedMultiset StageThreeLocalIdealCount StageThreeLocalCoefficients
open scoped NumberField

def factorCoeff (i : Fin 68) (p e : ℕ) : ℕ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    localCoeff (fun q : RingOfIntegers.monicFactorsMod (theta i) p => q.val.natDegree) e
  else 0

/-- The finite exponent count is now the actual ideal count, including every
ramified prime and every mixed residue-degree pattern. -/
theorem count_prime_power (i : Fin 68) (hi : 12 ≤ i.val) (p e : ℕ) [Fact p.Prime] :
    Nat.card (Fiber (K i) (p^e)) = factorCoeff i p e := by
  simp only [factorCoeff, dif_pos (Fact.out : p.Prime)]
  apply count_eq_of_equiv Fact.out (StageThreeCubicOrders.model_prime_equiv i hi p)
  intro Q
  have h := StageThreeCubicOrders.model_inertia_degree i hi p
    (StageThreeCubicOrders.model_prime_equiv i hi p Q)
  simpa only [Equiv.symm_apply_apply] using h

/-- With explicit labels for the distinct modular factors, any residue-degree
coefficient calculation can be used directly for the true ideal count. -/
theorem count_of_factor_labels (i : Fin 68) (hi : 12 ≤ i.val) (p e : ℕ) [Fact p.Prime]
    {α : Type} [Fintype α] [DecidableEq α]
    (q : RingOfIntegers.monicFactorsMod (theta i) p ≃ α) (w : α → ℕ)
    (hw : ∀ a : RingOfIntegers.monicFactorsMod (theta i) p, a.val.natDegree = w (q a)) :
    Nat.card (Fiber (K i) (p^e)) = localCoeff w e := by
  apply count_eq_of_equiv Fact.out ((StageThreeCubicOrders.model_prime_equiv i hi p).trans q)
  intro Q
  have h := StageThreeCubicOrders.model_inertia_degree i hi p
    (StageThreeCubicOrders.model_prime_equiv i hi p Q)
  simpa only [Equiv.symm_apply_apply, Equiv.trans_apply] using h.trans (hw _)

theorem count_mixed (i : Fin 68) (hi : 12 ≤ i.val) (p e : ℕ) [Fact p.Prime]
    (q : RingOfIntegers.monicFactorsMod (theta i) p ≃ Fin 2)
    (hw : ∀ a : RingOfIntegers.monicFactorsMod (theta i) p,
      a.val.natDegree = mixedWeight (q a)) :
    Nat.card (Fiber (K i) (p^e)) = e/2+1 :=
  (count_of_factor_labels i hi p e q mixedWeight hw).trans (mixed_localCoeff e)

private def counts (i : Fin 68) : ArithmeticFunction ℕ :=
  toArithmeticFunction (fun n => Nat.card (Fiber (K i) n))

private theorem counts_mult (i : Fin 68) : (counts i).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [counts, toArithmeticFunction, count_one]
  · intro m n hm hn hc
    simp [counts, toArithmeticFunction, hm, hn, count_mul hc]

/-- Prime-power coefficients determine the exact count at every positive norm. -/
theorem count_eq_factor_product (i : Fin 68) (hi : 12 ≤ i.val) {n : ℕ} (hn : n ≠ 0) :
    Nat.card (Fiber (K i) n) = ∏ p ∈ n.primeFactors, factorCoeff i p (n.factorization p) := by
  rw [show Nat.card (Fiber (K i) n) = counts i n by
    simp [counts, toArithmeticFunction, hn]]
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization (counts i) (counts_mult i) hn]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hpprime⟩
  simpa [counts, toArithmeticFunction, hpprime.ne_zero] using count_prime_power i hi p (n.factorization p)

end OMA.StageThreeCubicLocalCounts

#print axioms OMA.StageThreeCubicLocalCounts.count_prime_power
#print axioms OMA.StageThreeCubicLocalCounts.count_of_factor_labels
#print axioms OMA.StageThreeCubicLocalCounts.count_mixed
#print axioms OMA.StageThreeCubicLocalCounts.count_eq_factor_product
