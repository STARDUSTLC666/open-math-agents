import StageThreePowerOrder
import StageThreeCubicIndexData

/-! The displayed generators give the full rings of integers for all
56 cubic representatives, including every nonsquarefree discriminant. -/
noncomputable section
namespace OMA.StageThreeCubicOrders

open Polynomial NumberField Module Matrix
open StageThreeCoverage StageThreeCubicDiscriminant StageThreeCubicOrderMatrix
open StageThreeCubicSquarefreeOrders (K theta)
open scoped NumberField

theorem prime_test (i : Fin 68) (hi : 12 ≤ i.val) (p : ℕ) (hp : p.Prime)
    (hd : p^2 ∣ (discValue (model i)).natAbs)
    (u : Fin (pb i).dim → ZMod p) (z : 𝓞 (K i))
    (hz : (∑ j, ((u j).val : ℤ) • (theta i)^j.val) = (p : ℤ) • z) : u = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let e := finCongr (dim i hi)
  let U : Fin 3 → ZMod p := fun j => u (e.symm j)
  have hsum : (∑ j, ((u j).val : ℤ) • (theta i)^j.val) =
      ∑ j : Fin 3, ((U j).val : ℤ) • (theta i)^j.val := by
    exact Fintype.sum_equiv e _ _ (fun j => by simp [U, e])
  rw [hsum] at hz
  rw [Fin.sum_univ_three] at hz
  let M := mat (model i) ((U 0).val : ℤ) ((U 1).val : ℤ) ((U 2).val : ℤ)
  have hzK : (((U 0).val : ℤ) : K i) +
      (((U 1).val : ℤ) : K i) * (theta i : K i) +
      (((U 2).val : ℤ) : K i) * (theta i : K i)^2 =
      (((p : ℤ) • z : 𝓞 (K i)) : K i) := by
    have h := congrArg (algebraMap (𝓞 (K i)) (K i)) hz
    simpa only [map_add, map_mul, map_zsmul, map_intCast, map_natCast, map_pow,
      map_one, Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl,
      RingOfIntegers.coe_eq_algebraMap, pow_zero, pow_one, zsmul_eq_mul,
      mul_one] using h
  have hM : Algebra.leftMulMatrix (basis i hi) (((p : ℤ) • z : 𝓞 (K i)) : K i) =
      M.map (algebraMap ℤ ℚ) := by
    rw [← hzK]
    exact element_matrix i hi _ _ _
  have hc (k : ℕ) := StageThreePowerOrder.matrix_multiple_coeff
    (K i) (basis i hi) (p : ℤ) z M hM k
  have htrace : (p : ℤ) ∣ M.trace := by
    have h := hc 2
    simpa only [model_degree i hi, show 3-2=1 from rfl, pow_one,
      (coeffs M).1, dvd_neg] using h
  have hsecond : (p : ℤ)^2 ∣ second M := by
    have h := hc 1
    simpa only [model_degree i hi, show 3-1=2 from rfl, (coeffs M).2.1] using h
  have hdet : (p : ℤ)^3 ∣ M.det := by
    have h := hc 0
    simpa only [model_degree i hi, Nat.sub_zero, (coeffs M).2.2, dvd_neg] using h
  have h := StageThreeCubicIndexData.residue_test i hi p hp hd
    ⟨(U 0).val, ZMod.val_lt _⟩ ⟨(U 1).val, ZMod.val_lt _⟩
    ⟨(U 2).val, ZMod.val_lt _⟩ htrace hsecond hdet
  have hU : U = 0 := by
    funext j
    fin_cases j
    · exact (ZMod.val_eq_zero _).mp h.1
    · exact (ZMod.val_eq_zero _).mp h.2.1
    · exact (ZMod.val_eq_zero _).mp h.2.2
  funext j
  have h := congrFun hU (e j)
  simpa [U] using h

/-- Both maximality and the true field discriminant hold for every cubic row. -/
theorem model_order (i : Fin 68) (hi : 12 ≤ i.val) :
    discr (K i) = discValue (model i) ∧
      Algebra.adjoin ℤ ({theta i} : Set (𝓞 (K i))) = ⊤ := by
  exact StageThreePowerOrder.power_order_of_prime_test (K i) (pb i) (theta i) rfl
    (discValue (model i)) (model_power_basis_discr i hi) (prime_test i hi)

theorem model_discr_eq (i : Fin 68) (hi : 12 ≤ i.val) :
    discr (K i) = discValue (model i) := (model_order i hi).1

theorem model_exponent_one (i : Fin 68) (hi : 12 ≤ i.val) :
    RingOfIntegers.exponent (theta i) = 1 :=
  RingOfIntegers.exponent_eq_one_iff.mpr (model_order i hi).2

theorem model_prime_good (i : Fin 68) (hi : 12 ≤ i.val) (p : ℕ) (hp : p.Prime) :
    ¬p ∣ RingOfIntegers.exponent (theta i) := by
  rw [model_exponent_one i hi]
  exact hp.not_dvd_one

def model_prime_equiv (i : Fin 68) (hi : 12 ≤ i.val) (p : ℕ) [Fact p.Prime] :=
  NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (model_prime_good i hi p Fact.out)

theorem model_inertia_degree (i : Fin 68) (hi : 12 ≤ i.val) (p : ℕ) [Fact p.Prime]
    (q : RingOfIntegers.monicFactorsMod (theta i) p) :
    ((model_prime_equiv i hi p).symm q).val.inertiaDeg ℤ = q.val.natDegree :=
  NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (model_prime_good i hi p Fact.out) q.property

end OMA.StageThreeCubicOrders

#print axioms OMA.StageThreeCubicOrders.prime_test
#print axioms OMA.StageThreeCubicOrders.model_order
#print axioms OMA.StageThreeCubicOrders.model_discr_eq
#print axioms OMA.StageThreeCubicOrders.model_exponent_one
#print axioms OMA.StageThreeCubicOrders.model_prime_good
#print axioms OMA.StageThreeCubicOrders.model_inertia_degree
