import StageThreeCubicLocalTwo

/-! The first finite block of actual ideal counts, including ramification. -/
noncomputable section
namespace OMA.StageThreeCubicLocalTwoCounts

open Polynomial NumberField StageThreeFieldKernel StageThreeCoverage
open StageThreeWeightedMultiset StageThreeCubicFactorCertificate
open StageThreeCubicSquarefreeOrders (K)
open StageThreeCubicLocalTwoData StageThreeCubicLocalTwo

theorem rowFactor_degree (k : Fin 8) (j : Fin (rowSize k)) :
    (rowFactor k j).natDegree = rowWeight k j :=
  (((distinctRows k).getD j.val (.linear 0)).monicDegree (ZMod 2)).natDegree_eq

theorem rowFactor_injective (k : Fin 8) : Function.Injective (rowFactor k) := by
  intro a b h
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | norm_num [rowFactor, distinctRows, rowSize, Equation.poly, Equation.degree] at h
  all_goals
    have hc := congrArg (fun f : (ZMod 2)[X] => f.coeff 2) h
    norm_num [Polynomial.coeff_X, Polynomial.coeff_one] at hc

theorem rowFactor_range (k : Fin 8) (g : (ZMod 2)[X]) :
    g ∈ ((factorMultiset k).map (fun q => q.poly (ZMod 2))).toFinset ↔
      ∃ a : Fin (rowSize k), rowFactor k a = g := by
  fin_cases k <;> simp [factorMultiset, factorRows, rowFactor, rowSize, distinctRows, Fin.exists_fin_succ,
    eq_comm, or_comm]

theorem row_key_poly (j : Fin 56) :
    (model ⟨j.val+12, by omega⟩).poly (ZMod 2) = (modulusModel (rowKeys[j.val]!)).poly (ZMod 2) := by
  fin_cases j <;> norm_num [model, StageThreeFieldData.representatives, rowKeys, modulusModel,
    Equation.poly] <;> reduce_mod_char
  all_goals simp

theorem local_table : ∀ (k : Fin 8) (e : Fin 14),
    localCoeff (rowWeight k) e.val = (values[k.val]!)[e.val]! := by decide +kernel

/-- 56 cubic fields times 14 exponents, connected to genuine ideals. -/
theorem counts (j : Fin 56) (e : Fin 14) :
    Nat.card (StageTwoIdealCount.Fiber (K ⟨j.val+12, by omega⟩) (2^e.val)) =
      (values[(rowKeys[j.val]!).val]!)[e.val]! := by
  let i : Fin 68 := ⟨j.val+12, by omega⟩
  let k := rowKeys[j.val]!
  have hprod : ((factorMultiset k).map (fun q => q.poly (ZMod 2))).prod =
      (model i).poly (ZMod 2) := (factors_product k).trans (row_key_poly j).symm
  have h := count_from_labels i (by dsimp [i]; omega) 2 e.val (factorMultiset k)
    (factors_irreducible k) hprod (rowFactor k) (rowFactor_injective k) (rowFactor_range k)
  have hw : (fun a => (rowFactor k a).natDegree) = rowWeight k := funext (rowFactor_degree k)
  rw [hw] at h
  exact h.trans (local_table k e)

end OMA.StageThreeCubicLocalTwoCounts

#print axioms OMA.StageThreeCubicLocalTwoCounts.rowFactor_injective
#print axioms OMA.StageThreeCubicLocalTwoCounts.rowFactor_range
#print axioms OMA.StageThreeCubicLocalTwoCounts.row_key_poly
#print axioms OMA.StageThreeCubicLocalTwoCounts.local_table
#print axioms OMA.StageThreeCubicLocalTwoCounts.counts
