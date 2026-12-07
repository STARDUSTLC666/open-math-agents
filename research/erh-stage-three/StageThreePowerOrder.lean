import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Prime-denominator and characteristic-coefficient tests for integral power orders. -/
noncomputable section
namespace OMA.StageThreePowerOrder

open Polynomial NumberField Module Matrix
open scoped NumberField

/-- The matrix of multiplication by a prime multiple of an algebraic integer
has its kth characteristic coefficient divisible by the expected prime power.
The statement uses the actual ring of integers, not an external norm table. -/
theorem integral_multiple_coeff (K : Type) [Field K] [NumberField K]
    (p : ℤ) (z : 𝓞 K) (k : ℕ) :
    p ^ (Module.finrank ℚ K-k) ∣
      (Algebra.leftMulMatrix (RingOfIntegers.basis K) (p • z)).charpoly.coeff k := by
  classical
  have hm (i j) :
      Algebra.leftMulMatrix (RingOfIntegers.basis K) (p • z) i j ∈
        Ideal.span ({p} : Set ℤ) := by
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have h := Matrix.coeff_charpoly_mem_ideal_pow hm k
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) = Module.finrank ℚ K := by
    rw [← RingOfIntegers.rank K]
    exact (Module.finrank_eq_card_basis (RingOfIntegers.basis K)).symm
  simpa only [hcard] using h

/-- Localization carries the characteristic polynomial of an integral
multiplication matrix to the characteristic polynomial in any rational basis. -/
theorem integral_charpoly (K : Type) [Field K] [NumberField K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K) (z : 𝓞 K) :
    (Algebra.leftMulMatrix b (z : K)).charpoly =
      ((Algebra.leftMulMatrix (RingOfIntegers.basis K) z).charpoly).map (algebraMap ℤ ℚ) := by
  classical
  rw [← Matrix.charpoly_map]
  change (Algebra.leftMulMatrix b (z : K)).charpoly =
    ((algebraMap ℤ ℚ).mapMatrix
      (Algebra.leftMulMatrix (RingOfIntegers.basis K) z)).charpoly
  rw [Algebra.map_leftMulMatrix_localization ℤ (nonZeroDivisors ℤ)
    (Rₘ := ℚ) (Sₘ := K)]
  change (LinearMap.toMatrix b b (Algebra.lmul ℚ K (z : K))).charpoly =
    (LinearMap.toMatrix (integralBasis K) (integralBasis K)
      (Algebra.lmul ℚ K (z : K))).charpoly
  simp only [LinearMap.charpoly_toMatrix]

/-- An integer matrix representing a prime multiple in any rational basis
inherits the characteristic-coefficient divisibilities from the integral basis. -/
theorem matrix_multiple_coeff (K : Type) [Field K] [NumberField K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (p : ℤ) (z : 𝓞 K) (M : Matrix ι ι ℤ)
    (hM : Algebra.leftMulMatrix b ((p • z : 𝓞 K) : K) =
      M.map (algebraMap ℤ ℚ)) (k : ℕ) :
    p ^ (Module.finrank ℚ K-k) ∣ M.charpoly.coeff k := by
  have h : M.charpoly.map (algebraMap ℤ ℚ) =
      ((Algebra.leftMulMatrix (RingOfIntegers.basis K) (p • z)).charpoly).map
        (algebraMap ℤ ℚ) := by
    rw [← Matrix.charpoly_map, ← hM]
    exact integral_charpoly K b (p • z)
  have he := Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective h
  rw [he]
  exact integral_multiple_coeff K p z k

/-- If the power order is not maximal, an index prime gives a nonzero
residue vector representing a prime multiple of a genuine algebraic integer. -/
theorem power_order_of_prime_test (K : Type) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (θ : 𝓞 K) (hθ : (θ : K) = pb.gen)
    (d : ℤ) (hd : Algebra.discr ℚ pb.basis = (d : ℚ))
    (htest : ∀ (p : ℕ), p.Prime → p^2 ∣ d.natAbs →
      ∀ (u : Fin pb.dim → ZMod p) (z : 𝓞 K),
        (∑ j, ((u j).val : ℤ) • θ^j.val) = (p : ℤ) • z → u = 0) :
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
      rw [hθ], integralBasis_repr_apply]
    rfl
  have hdet : (P.map (algebraMap ℤ ℚ)).det = (P.det : ℚ) :=
    ((algebraMap ℤ ℚ).map_det P).symm
  have hb : Algebra.discr ℚ b = (discr K : ℚ) := by
    dsimp only [b]
    rw [Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
  have hh := Algebra.discr_of_matrix_vecMul b (b.toMatrix pb.basis)
  rw [Basis.toMatrix_map_vecMul, he, hdet, hb, hd] at hh
  have hZ : d = P.det ^ 2 * discr K := by exact_mod_cast hh
  have hunit : IsUnit P.det := by
    by_contra hnu
    have hn : P.det.natAbs ≠ 1 := by
      intro hn
      exact hnu ((Int.isUnit_iff_natAbs_eq).2 hn)
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hn
    have : Fact p.Prime := ⟨hp⟩
    have hpZ : (p : ℤ) ∣ P.det := Int.natCast_dvd.mpr hpm
    have hpd : p^2 ∣ d.natAbs := by
      rw [hZ, Int.natAbs_mul, Int.natAbs_pow]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpm 2) _
    have hzero : (P.map (Int.castRingHom (ZMod p))).det = 0 := by
      change ((Int.castRingHom (ZMod p)).mapMatrix P).det = 0
      rw [← RingHom.map_det]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpZ
    obtain ⟨u, hu, hPu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
    have hdiv (i : Fin pb.dim) : (p : ℤ) ∣ ∑ j, P i j * ((u j).val : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      have hi := congrFun hPu i
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply,
        Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
        Int.coe_castRingHom] using hi
    choose w hw using hdiv
    let c : Fin pb.dim →₀ ℤ := Finsupp.equivFunOnFinite.symm w
    have hc (i : Fin pb.dim) : c i = w i := by
      change Finsupp.equivFunOnFinite c i = w i
      simp [c]
    let z : 𝓞 K := bZ.repr.symm c
    have hz : (∑ j, ((u j).val : ℤ) • θ^j.val) = (p : ℤ) • z := by
      apply bZ.ext_elem
      intro i
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        smul_eq_mul]
      have hzrepr : bZ.repr z i = w i := by
        simp only [z, LinearEquiv.apply_symm_apply]
        exact hc i
      have hP (j : Fin pb.dim) : bZ.repr (θ ^ j.val) i = P i j := by
        simp [P, v, Basis.toMatrix_apply]
      simp only [hP, hzrepr]
      rw [← hw i]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    exact hu (htest p hp hpd u z hz)
  constructor
  · have hsq : P.det^2 = 1 := by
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

end OMA.StageThreePowerOrder

#print axioms OMA.StageThreePowerOrder.integral_multiple_coeff
#print axioms OMA.StageThreePowerOrder.integral_charpoly
#print axioms OMA.StageThreePowerOrder.matrix_multiple_coeff
#print axioms OMA.StageThreePowerOrder.power_order_of_prime_test
