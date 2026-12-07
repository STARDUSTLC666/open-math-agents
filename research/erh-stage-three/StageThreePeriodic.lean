import StageThreeRationalAnalytic
import Mathlib.NumberTheory.LSeries.ZMod

/-! The analytic error bound for an entire periodic Dirichlet row. -/
noncomputable section
namespace OMA.StageThreePeriodic
open Complex Finset Set StageThreeHurwitz StageThreeRationalAnalytic

variable {q : ℕ} [NeZero q]

/-- The positive first argument in a residue class, in units of the modulus. -/
def start (j : ZMod q) : ℝ := if j = 0 then 1 else j.val / (q:ℝ)

private theorem start_pos (j : ZMod q) : 0 < start j := by
  unfold start
  split_ifs with h
  · norm_num
  · exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero j).mp h)))
      (Nat.cast_pos.mpr (NeZero.pos q))

private theorem start_le_one (j : ZMod q) : start j ≤ 1 := by
  unfold start
  split_ifs with h
  · exact le_rfl
  · exact (div_le_one (Nat.cast_pos.mpr (NeZero.pos q))).mpr (by exact_mod_cast (ZMod.val_lt j).le)

private theorem hurwitz_eq {s : ℂ} (hs : 1 < s.re) (j : ZMod q) :
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s =
      ∑' n : ℕ, value s (start j+n) := by
  have hs0 : s ≠ 0 := ne_zero_of_one_lt_re hs
  have eq (n : ℕ) (a : ℝ) : 1 / ((n:ℂ)+(a:ℂ))^s = value s (a+n) := by
    rw [value, Complex.ofReal_add, Complex.ofReal_natCast, cpow_neg, one_div, add_comm (a:ℂ)]
  by_cases hj : j = 0
  · subst j
    have h := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := (0:ℝ))
      (by constructor <;> norm_num) hs
    have h0 : HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (0 : ZMod q)) s =
        ∑' n : ℕ, 1 / ((n:ℂ)+(0:ℝ))^s := by simpa using h.tsum_eq.symm
    rw [h0, h.summable.tsum_eq_zero_add]
    simp only [Nat.cast_zero, Complex.ofReal_zero, add_zero, zero_cpow hs0, div_zero, zero_add, start, if_true]
    apply tsum_congr
    intro n
    simpa only [Nat.cast_add, Nat.cast_one, Complex.ofReal_one, add_zero] using eq n 1
  · have ha : ((j.val : ℝ)/(q:ℝ)) ∈ Set.Icc 0 1 := by
      rw [← show start j = ((j.val:ℝ)/(q:ℝ)) by simp [start,hj]]
      exact ⟨(start_pos j).le, start_le_one j⟩
    rw [ZMod.toAddCircle_apply, ← (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha hs).tsum_eq]
    apply tsum_congr
    intro n
    simpa only [start, if_neg hj] using eq n ((j.val:ℝ)/(q:ℝ))

/-- A finite sum plus three Euler–Maclaurin corrections in each residue class. -/
def approximationPeriodic (Φ : ZMod q → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  (q:ℂ)^(-s) * ∑ j : ZMod q, Φ j * approximation (start j) N s

theorem error_periodic {Φ : ZMod q → ℂ} (hΦ : ∀ j, ‖Φ j‖ ≤ 1)
    {s : ℂ} (hRe : 1 < s.re) (hn : ‖s‖ ≤ 4) {N : ℕ} (hN : 1 ≤ N) :
    ‖ZMod.LFunction Φ s - approximationPeriodic Φ N s‖ ≤ 1/(3*(N:ℝ)^6) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  let e : ℝ := 1/(3*(N:ℝ)^6)
  have he : 0 ≤ e := by positivity
  have hterm (j : ZMod q) : ‖Φ j * (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s -
      approximation (start j) N s)‖ ≤ e := by
    have h := approximation_error_small hRe hn (start_pos j) N (by linarith [start_pos j])
    have hNsum : (N:ℝ)^6 ≤ (start j+N)^6 :=
      pow_le_pow_left₀ (Nat.cast_nonneg N) (by linarith [start_pos j]) 6
    rw [norm_mul, hurwitz_eq hRe j]
    have hmon : 1/(3*(start j+N)^6) ≤ e := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith only [hNsum]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hΦ j)).trans (h.trans hmon)
  have hnorm : ‖(q:ℂ)^(-s)‖ ≤ 1/(q:ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    exact (Real.rpow_le_rpow_of_exponent_le hq (by linarith : -s.re ≤ -1)).trans_eq (by
      rw [Real.rpow_neg_one,one_div])
  unfold ZMod.LFunction approximationPeriodic
  rw [← mul_sub, ← sum_sub_distrib, norm_mul]
  simp only [← mul_sub]
  calc
    _ ≤ (1/(q:ℝ)) * (∑ j : ZMod q, e) := by
      apply mul_le_mul hnorm ((norm_sum_le _ _).trans (sum_le_sum fun j _ => hterm j))
        (norm_nonneg _) (by positivity)
    _ = e := by
      simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, one_div]
      field_simp

theorem approximationPeriodic_analytic (Φ : ZMod q → ℂ) (N : ℕ) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (approximationPeriodic Φ N) s := by
  have hq : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold approximationPeriodic
  simp_rw [Complex.cpow_def_of_ne_zero hq]
  exact (by fun_prop : AnalyticAt ℂ (fun t => Complex.exp (Complex.log (q:ℂ) * -t)) s).mul
    (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul
      (approximation_analytic (start_pos j) N hs))

end OMA.StageThreePeriodic

#print axioms OMA.StageThreePeriodic.error_periodic
#print axioms OMA.StageThreePeriodic.approximationPeriodic_analytic
