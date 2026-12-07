import StageThreeCubicDiscriminant
import Mathlib.Data.Nat.Squarefree
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind

/-! Exact discriminants and integral power orders for the squarefree part of
the cubic census. No assertion is made here for nonsquarefree discriminants. -/
noncomputable section
namespace OMA.StageThreeCubicSquarefreeOrders

open Polynomial NumberField Module StageThreeCoverage StageThreeFieldKernel
open StageThreeCubicDiscriminant
open scoped NumberField

/-- A squarefree discriminant of an integral power basis forces its integer
change-of-basis matrix to be unimodular. Thus it generates the full ring of
integers, and its discriminant is the field discriminant. -/
theorem power_order_of_squarefree (K : Type) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (θ : 𝓞 K) (hθ : (θ : K) = pb.gen)
    (d : ℤ) (hd : Algebra.discr ℚ pb.basis = (d : ℚ)) (hs : Squarefree d) :
    discr K = d ∧ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) = ⊤ := by
  classical
  let e := (integralBasis K).indexEquiv pb.basis
  let b := (integralBasis K).reindex e
  let bZ := (RingOfIntegers.basis K).reindex e
  let v (j : Fin pb.dim) : 𝓞 K := θ ^ j.val
  let P : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := bZ.toMatrix v
  have he : b.toMatrix pb.basis = P.map (algebraMap ℤ ℚ) := by
    ext i j
    simp only [Basis.toMatrix_apply, b, bZ, P, Basis.repr_reindex_apply]
    rw [show pb.basis j = algebraMap (𝓞 K) K (v j) by
      dsimp only [v]
      rw [pb.basis_eq_pow, map_pow]
      change pb.gen ^ j.val = (θ : K) ^ j.val
      rw [hθ],
      integralBasis_repr_apply]
    rfl
  have hdet : (P.map (algebraMap ℤ ℚ)).det = (P.det : ℚ) :=
    ((algebraMap ℤ ℚ).map_det P).symm
  have hb : Algebra.discr ℚ b = (discr K : ℚ) := by
    dsimp only [b]
    rw [Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
  have hh := Algebra.discr_of_matrix_vecMul b (b.toMatrix pb.basis)
  rw [Basis.toMatrix_map_vecMul, he, hdet, hb, hd] at hh
  have hZ : d = P.det ^ 2 * discr K := by exact_mod_cast hh
  have hunit : IsUnit P.det := hs P.det ⟨discr K, by simpa [pow_two] using hZ⟩
  constructor
  · have hsq : P.det ^ 2 = 1 := by
      rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]
    simpa [hsq] using hZ.symm
  · apply Algebra.eq_top_iff.mpr
    intro z
    obtain ⟨w, hw⟩ := (P.toLinearEquiv bZ hunit).surjective z
    have hmap : (P.toLinearEquiv bZ hunit) w = ∑ j, (bZ.repr w j) • v j := by
      calc
        _ = (P.toLinearEquiv bZ hunit) (∑ j, (bZ.repr w j) • bZ j) :=
          congrArg (P.toLinearEquiv bZ hunit) (bZ.sum_repr w).symm
        _ = ∑ j, (bZ.repr w j) • (P.toLinearEquiv bZ hunit) (bZ j) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          exact map_smul _ _ _
        _ = _ := ?_
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      change Matrix.toLin bZ bZ P (bZ j) = v j
      rw [Matrix.toLin_self]
      exact bZ.sum_repr (v j)
    rw [← hw, hmap]
    apply Subalgebra.sum_mem
    intro j _
    exact Subalgebra.smul_mem _
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ θ) _) _

instance (i : Fin 68) : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩

abbrev K (i : Fin 68) := AdjoinRoot ((model i).poly ℚ)

theorem root_integral (i : Fin 68) : IsIntegral ℤ (AdjoinRoot.root ((model i).poly ℚ)) := by
  refine ⟨(model i).poly ℤ, ((model i).monicDegree ℤ).monic, ?_⟩
  change aeval (AdjoinRoot.root ((model i).poly ℚ)) ((model i).poly ℤ) = 0
  rw [← aeval_map_algebraMap ℚ, (model i).ratPoly]
  exact (AdjoinRoot.aeval_eq (f := (model i).poly ℚ) _).trans AdjoinRoot.mk_self

def theta (i : Fin 68) : 𝓞 (K i) := ⟨_, root_integral i⟩

theorem theta_minpoly (i : Fin 68) : minpoly ℤ (theta i) = (model i).poly ℤ := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ (K i) (theta i).isIntegral]
  change minpoly ℚ (AdjoinRoot.root ((model i).poly ℚ)) = _
  exact (AdjoinRoot.minpoly_powerBasis_gen_of_monic ((model i).monicDegree ℚ).monic).trans
    (model i).ratPoly.symm

/-- This predicate is checked on the explicit polynomial data, not on an
uncomputed field discriminant. -/
def Eligible (i : Fin 68) : Prop := 12 ≤ i.val ∧ Squarefree (discValue (model i)).natAbs

instance (i : Fin 68) : Decidable (Eligible i) := by unfold Eligible; infer_instance

/-- Exactly 26 cubic representatives have squarefree polynomial discriminant. -/
theorem eligible_count : (Finset.univ.filter Eligible).card = 26 := by decide +kernel

theorem model_order (i : Fin 68) (hi : Eligible i) :
    discr (K i) = discValue (model i) ∧ Algebra.adjoin ℤ ({theta i} : Set (𝓞 (K i))) = ⊤ := by
  exact power_order_of_squarefree (K i)
    (AdjoinRoot.powerBasis ((model i).monicDegree ℚ).ne_zero) (theta i) rfl
    (discValue (model i)) (model_power_basis_discr i hi.1) (Int.squarefree_natAbs.mp hi.2)

theorem model_discr_eq (i : Fin 68) (hi : Eligible i) :
    discr (K i) = discValue (model i) := (model_order i hi).1

/-- The index condition required by the Kummer-Dedekind factorization API
is discharged for all rational primes in these 26 fields. -/
theorem model_exponent_one (i : Fin 68) (hi : Eligible i) :
    RingOfIntegers.exponent (theta i) = 1 :=
  RingOfIntegers.exponent_eq_one_iff.mpr (model_order i hi).2

theorem model_prime_good (i : Fin 68) (hi : Eligible i) (p : ℕ) (hp : p.Prime) :
    ¬p ∣ RingOfIntegers.exponent (theta i) := by
  rw [model_exponent_one i hi]
  exact hp.not_dvd_one

/-- The local polynomial used by the external ideal-count calculation is
exactly the reduction of the generator's minimal polynomial. -/
theorem model_factors (i : Fin 68) (p : ℕ) [Fact p.Prime] :
    RingOfIntegers.monicFactorsMod (theta i) p =
      (UniqueFactorizationMonoid.normalizedFactors ((model i).poly (ZMod p))).toFinset := by
  rw [RingOfIntegers.monicFactorsMod, theta_minpoly]
  congr 2
  generalize model i = q
  cases q <;> simp [Equation.poly]

/-- Every prime ideal is matched with one distinct irreducible factor. -/
def model_prime_equiv (i : Fin 68) (hi : Eligible i) (p : ℕ) [Fact p.Prime] :=
  NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (model_prime_good i hi p Fact.out)

theorem model_inertia_degree (i : Fin 68) (hi : Eligible i) (p : ℕ) [Fact p.Prime]
    (q : RingOfIntegers.monicFactorsMod (theta i) p) :
    ((model_prime_equiv i hi p).symm q).val.inertiaDeg ℤ = q.val.natDegree :=
  NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (model_prime_good i hi p Fact.out) q.property

end OMA.StageThreeCubicSquarefreeOrders

#print axioms OMA.StageThreeCubicSquarefreeOrders.power_order_of_squarefree
#print axioms OMA.StageThreeCubicSquarefreeOrders.eligible_count
#print axioms OMA.StageThreeCubicSquarefreeOrders.theta_minpoly
#print axioms OMA.StageThreeCubicSquarefreeOrders.model_discr_eq
#print axioms OMA.StageThreeCubicSquarefreeOrders.model_exponent_one
#print axioms OMA.StageThreeCubicSquarefreeOrders.model_prime_good
#print axioms OMA.StageThreeCubicSquarefreeOrders.model_factors
#print axioms OMA.StageThreeCubicSquarefreeOrders.model_inertia_degree
