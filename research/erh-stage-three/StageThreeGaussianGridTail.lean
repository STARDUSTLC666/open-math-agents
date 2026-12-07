import StageThreeCubicError

/-! A geometric bound for the samples outside the cubic contour's finite grid. -/
noncomputable section
namespace OMA.StageThreeGaussianGridTail

open Real

def pair (f : ℤ → ℂ) (n : ℕ) : ℂ :=
  f ((n : ℤ)+1) + f (-((n : ℤ)+1))

def centerSum (f : ℤ → ℂ) (k : ℕ) : ℂ :=
  f 0 + ∑ n ∈ Finset.range k, pair f n

private theorem exp_neg_square_succ (n : ℕ) :
    exp (-((n : ℝ)+1)^2/3200) ≤ exp (-1/3200) ^ (n+1) := by
  rw [← exp_nat_mul]
  apply exp_le_exp.mpr
  push_cast
  nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]

private theorem exp_neg_square_after (n : ℕ) :
    exp (-((n : ℝ)+720+1)^2/3200) ≤ exp (-162) * exp (-9/20) ^ (n+1) := by
  rw [← exp_nat_mul, ← exp_add]
  apply exp_le_exp.mpr
  push_cast
  nlinarith [sq_nonneg ((n : ℝ)+1)]

/-- A grid with a Gaussian envelope is summable and its part outside [-720,720]
has an explicit bound. The parameter 3200 incorporates the mesh 1/5. -/
theorem grid_tail_error {f : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n : ℤ, ‖f n‖ ≤ C * exp (-(n : ℝ)^2/3200)) :
    ‖(∑' n : ℤ, f n) - centerSum f 720‖ ≤
      2 * C * exp (-162) * exp (-9/20) / (1-exp (-9/20)) := by
  let P (n : ℕ) := f (n : ℤ)
  let N (n : ℕ) := f (-((n : ℤ)+1))
  have hp (n : ℕ) : ‖P (n+1)‖ ≤ C * exp (-((n : ℝ)+1)^2/3200) := by
    simpa [P] using hf (((n : ℤ)+1))
  have hn (n : ℕ) : ‖N n‖ ≤ C * exp (-((n : ℝ)+1)^2/3200) := by
    have h := hf (-((n : ℤ)+1))
    push_cast at h
    rwa [neg_sq] at h
  have hg := (summable_geometric_of_lt_one (exp_nonneg (-1/3200))
    (exp_lt_one_iff.mpr (by norm_num : (-1/3200 : ℝ) < 0))).mul_left C
  have hgs : Summable (fun n : ℕ => C * exp (-1/3200) ^ (n+1)) :=
    (summable_nat_add_iff 1).2 hg
  have hspos : Summable (fun n : ℕ => ‖P (n+1)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n =>
      (hp n).trans (mul_le_mul_of_nonneg_left (exp_neg_square_succ n) hC)) hgs
  have hsneg : Summable (fun n : ℕ => ‖N n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n =>
      (hn n).trans (mul_le_mul_of_nonneg_left (exp_neg_square_succ n) hC)) hgs
  have hP : Summable P := (summable_nat_add_iff 1).1 hspos.of_norm
  have hN : Summable N := hsneg.of_norm
  have hpair : Summable (pair f) := hspos.of_norm.add hN
  have hsplit : (∑' n : ℤ, f n) = f 0 + ∑' n : ℕ, pair f n := by
    have hzero : (∑' n : ℕ, P n) = f 0 + ∑' n : ℕ, P (n+1) := by
      simpa [P] using (hP.sum_add_tsum_nat_add 1).symm
    rw [tsum_of_nat_of_neg_add_one hP hN, hzero, add_assoc, ← hspos.of_norm.tsum_add hN]
    rfl
  have hpair' (n : ℕ) : ‖pair f n‖ ≤ 2*C*exp (-((n : ℝ)+1)^2/3200) := by
    apply (norm_add_le _ _).trans
    simpa only [pair, P, N, Nat.cast_add, Nat.cast_one, two_mul, add_mul] using add_le_add (hp n) (hn n)
  let q : ℝ := exp (-9/20)
  let B : ℝ := 2*C*exp (-162)
  have hq0 : 0 ≤ q := exp_nonneg _
  have hq1 : q < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hBg : Summable (fun n : ℕ => B * q ^ (n+1)) :=
    (summable_nat_add_iff 1).2 ((summable_geometric_of_lt_one hq0 hq1).mul_left B)
  have ht (n : ℕ) : ‖pair f (n+720)‖ ≤ B*q^(n+1) := by
    refine (hpair' (n+720)).trans ?_
    push_cast
    have he := mul_le_mul_of_nonneg_left (exp_neg_square_after n) (by positivity : 0 ≤ 2*C)
    simpa only [B, q, mul_assoc] using he
  have htS : Summable (fun n : ℕ => ‖pair f (n+720)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ht hBg
  have htEq : (∑' n : ℕ, B*q^(n+1)) = B*q/(1-q) := by
    calc
      _ = ∑' n : ℕ, (B*q)*q^n := by
        apply tsum_congr
        intro n
        rw [pow_succ]
        ring
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  rw [hsplit, centerSum, ← hpair.sum_add_tsum_nat_add 720, ← add_assoc, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm htS).trans ((htS.tsum_le_tsum ht hBg).trans_eq htEq)

end OMA.StageThreeGaussianGridTail

#print axioms OMA.StageThreeGaussianGridTail.grid_tail_error
