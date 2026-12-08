import StageThreeCubicLocalTwoData

/-! Exact prime-two ideal counts for every cubic representative. -/
noncomputable section
namespace OMA.StageThreeCubicLocalTwo

open Polynomial NumberField StageThreeFieldKernel StageThreeCoverage
open StageThreeWeightedMultiset StageThreeCubicFactorCertificate
open StageThreeCubicSquarefreeOrders (K)
open StageThreeCubicLocalTwoData

def modulusModel (k : Fin 8) : Equation :=
  .cubic (k.val / 4) ((k.val / 2) % 2) (k.val % 2)

def factorRows (k : Fin 8) : List Equation :=
  match k.val with
  | 0 => [.linear 0, .linear 0, .linear 0]
  | 1 => [.linear 1, .quadratic 1 1]
  | 2 => [.linear 0, .linear 1, .linear 1]
  | 3 => [.cubic 0 1 1]
  | 4 => [.linear 0, .linear 0, .linear 1]
  | 5 => [.cubic 1 0 1]
  | 6 => [.linear 0, .quadratic 1 1]
  | _ => [.linear 1, .linear 1, .linear 1]

def factorMultiset (k : Fin 8) : Multiset Equation := ↑(factorRows k)

def distinctRows (k : Fin 8) : List Equation :=
  match k.val with
  | 0 => [.linear 0]
  | 1 => [.linear 1, .quadratic 1 1]
  | 2 => [.linear 0, .linear 1]
  | 3 => [.cubic 0 1 1]
  | 4 => [.linear 0, .linear 1]
  | 5 => [.cubic 1 0 1]
  | 6 => [.linear 0, .quadratic 1 1]
  | _ => [.linear 1]

def rowSize (k : Fin 8) : ℕ := if k.val = 1 ∨ k.val = 2 ∨ k.val = 4 ∨ k.val = 6 then 2 else 1

def rowFactor (k : Fin 8) (j : Fin (rowSize k)) : (ZMod 2)[X] :=
  ((distinctRows k).getD j.val (.linear 0)).poly (ZMod 2)

def rowWeight (k : Fin 8) (j : Fin (rowSize k)) : ℕ :=
  ((distinctRows k).getD j.val (.linear 0)).degree

private theorem irreducible_linear (c : ℤ) : Irreducible ((Equation.linear c).poly (ZMod 2)) := by
  apply Polynomial.irreducible_of_degree_eq_one
  rw [Polynomial.degree_eq_natDegree ((Equation.linear c).monicDegree (ZMod 2)).monic.ne_zero,
    ((Equation.linear c).monicDegree (ZMod 2)).natDegree_eq]
  rfl

private theorem irreducible_quadratic : Irreducible ((Equation.quadratic 1 1).poly (ZMod 2)) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [((Equation.quadratic 1 1).monicDegree (ZMod 2)).natDegree_eq]
    decide
  · intro x
    simp only [Polynomial.IsRoot, Equation.poly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    fin_cases x <;> decide +kernel

private theorem irreducible_cubic0 : Irreducible ((Equation.cubic 0 1 1).poly (ZMod 2)) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [((Equation.cubic 0 1 1).monicDegree (ZMod 2)).natDegree_eq]
    decide
  · intro x
    simp only [Polynomial.IsRoot, Equation.poly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    fin_cases x <;> decide +kernel

private theorem irreducible_cubic1 : Irreducible ((Equation.cubic 1 0 1).poly (ZMod 2)) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [((Equation.cubic 1 0 1).monicDegree (ZMod 2)).natDegree_eq]
    decide
  · intro x
    simp only [Polynomial.IsRoot, Equation.poly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    fin_cases x <;> decide +kernel

theorem factors_irreducible (k : Fin 8) (q : Equation) (hq : q ∈ factorMultiset k) :
    Irreducible (q.poly (ZMod 2)) := by
  fin_cases k <;> simp [factorMultiset, factorRows] at hq <;>
    aesop (add safe [irreducible_linear, irreducible_quadratic, irreducible_cubic0,
      irreducible_cubic1])

theorem factors_product (k : Fin 8) :
    ((factorMultiset k).map (fun q => q.poly (ZMod 2))).prod =
      (modulusModel k).poly (ZMod 2) := by
  fin_cases k <;> norm_num [factorMultiset, factorRows, modulusModel, Equation.poly] <;> ring_nf <;> reduce_mod_char

end OMA.StageThreeCubicLocalTwo

#print axioms OMA.StageThreeCubicLocalTwo.factors_irreducible
#print axioms OMA.StageThreeCubicLocalTwo.factors_product
