import StageThreeCubicIdealCount
import Mathlib.Data.Nat.Choose.Sum

/-! A multiplicative threefold-divisor majorant for all positive ideal norms. -/
noncomputable section
namespace OMA.StageThreeCubicMajorant

open ArithmeticFunction StageTwoIdealCount

variable (K : Type) [Field K] [NumberField K]

def divisorThree : ArithmeticFunction ℕ :=
  zeta * (zeta * zeta)

private theorem divisorTwo_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (zeta * zeta) (p^e) = Nat.multichoose 2 e := by
  rw [zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp [hp.ne_zero]

theorem divisorThree_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    divisorThree (p^e) = Nat.multichoose 3 e := by
  rw [divisorThree, zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp only [divisorTwo_prime_power hp]
  rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
  have he : 3+e-1 = e+2 := by omega
  rw [he]
  exact (Nat.choose_symm_add (a := e) (b := 2)).symm

private def counts : ArithmeticFunction ℕ :=
  toArithmeticFunction (fun n => Nat.card (Fiber K n))

private theorem counts_mult : (counts K).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [counts, toArithmeticFunction, count_one]
  · intro m n hm hn hc
    simp [counts, toArithmeticFunction, hm, hn, count_mul (K := K) hc]

/-- In degree at most three, the number of ideals of every positive norm is
bounded by the coefficients of the cube of the Riemann zeta series. -/
theorem count_le (hd : Module.finrank ℚ K ≤ 3) {n : ℕ} (hn : n ≠ 0) :
    Nat.card (Fiber K n) ≤ divisorThree n := by
  have hm : divisorThree.IsMultiplicative :=
    isMultiplicative_zeta.mul (isMultiplicative_zeta.mul isMultiplicative_zeta)
  rw [show Nat.card (Fiber K n) = counts K n by simp [counts, toArithmeticFunction, hn]]
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (counts K) (counts_mult K) hn,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization divisorThree hm hn]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  dsimp only
  rw [divisorThree_prime_power hp']
  simpa [counts, toArithmeticFunction, hp'.ne_zero] using
    StageThreeCubicIdealCount.prime_power_count_le hp' hd (n.factorization p)

end OMA.StageThreeCubicMajorant

#print axioms OMA.StageThreeCubicMajorant.divisorThree_prime_power
#print axioms OMA.StageThreeCubicMajorant.count_le
