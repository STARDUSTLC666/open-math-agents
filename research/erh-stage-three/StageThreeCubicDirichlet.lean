import StageThreeCauchyPole

/-! Absolute truncation bounds for the Dedekind zeta series on the shifted contour. -/
noncomputable section
namespace OMA.StageThreeCubicDirichlet
open Complex NumberField
open scoped Real

private abbrev idealCount (K : Type) [Field K] [NumberField K] (n : ℕ) : ℂ :=
  DedekindMellin.coeff K n

def finiteZeta (K : Type) [Field K] [NumberField K] (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (N+1), LSeries.term (idealCount K) s n

/-- Total absolute mass at the comparison point; all the ideal counts are nonnegative. -/
def mass (K : Type) [Field K] [NumberField K] (a : ℝ) : ℝ :=
  ∑' n, ‖LSeries.term (idealCount K) (a : ℂ) n‖

private theorem scaled_term (K : Type) [Field K] [NumberField K] {N n : ℕ}
    (hN : 0 < N) (hn : N ≤ n) {a : ℝ} {s : ℂ} (h : a ≤ s.re) :
    ‖LSeries.term (idealCount K) s n‖ ≤
      ‖LSeries.term (idealCount K) (a : ℂ) n‖ / (N : ℝ)^(s.re-a) := by
  have npos : 0 < n := hN.trans_le hn
  have hx : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr npos
  have hp : (n : ℝ)^s.re = (n : ℝ)^a * (n : ℝ)^(s.re-a) := by
    rw [← Real.rpow_add hx, add_sub_cancel]
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, if_neg npos.ne', if_neg npos.ne',
    Complex.ofReal_re, hp, ← div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hn) (sub_nonneg.mpr h))

/-- Uniform bound throughout each vertical line on the right of the comparison point. -/
theorem truncation (K : Type) [Field K] [NumberField K] {N : ℕ} (hN : 0 < N)
    {a : ℝ} (ha : 1 < a) {s : ℂ} (h : a ≤ s.re) :
    ‖dedekindZeta K s - finiteZeta K N s‖ ≤ mass K a / (N : ℝ)^(s.re-a) := by
  let z (n : ℕ) := LSeries.term (idealCount K) s n
  let y (n : ℕ) := ‖LSeries.term (idealCount K) (a : ℂ) n‖
  have hz : Summable z := DedekindMellin.summable K (ha.trans_le h)
  have hy : Summable y := (DedekindMellin.summable K (s := (a : ℂ)) (by simpa)).norm
  have hsplit : finiteZeta K N s + (∑' k : ℕ, z (k+(N+1))) = dedekindZeta K s :=
    hz.sum_add_tsum_nat_add (N+1)
  have htail : Summable (fun k : ℕ => z (k+(N+1))) := (summable_nat_add_iff (N+1)).mpr hz
  have hmass : Summable (fun k : ℕ => y (k+(N+1))) := (summable_nat_add_iff (N+1)).mpr hy
  have hrest : (∑' k : ℕ, y (k+(N+1))) ≤ mass K a := by
    rw [show mass K a = ∑' n, y n from rfl, ← hy.sum_add_tsum_nat_add (N+1)]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  rw [← hsplit, add_sub_cancel_left]
  calc
    ‖∑' k : ℕ, z (k+(N+1))‖ ≤ ∑' k : ℕ, ‖z (k+(N+1))‖ :=
      norm_tsum_le_tsum_norm htail.norm
    _ ≤ ∑' k : ℕ, y (k+(N+1)) / (N : ℝ)^(s.re-a) :=
      htail.norm.tsum_le_tsum (fun k => scaled_term K hN (by omega : N ≤ k+(N+1)) h)
        (hmass.div_const _)
    _ = (∑' k : ℕ, y (k+(N+1))) / (N : ℝ)^(s.re-a) := tsum_div_const
    _ ≤ mass K a / (N : ℝ)^(s.re-a) := div_le_div_of_nonneg_right hrest (by positivity)

/-- The parameters used to bound the cubic contour tail on the line of real part 44. -/
theorem truncation_8192 (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : s.re = 44) :
    ‖dedekindZeta K s - finiteZeta K 8192 s‖ ≤ mass K 2 / (8192 : ℝ)^42 := by
  have h := truncation K (N := 8192) (by decide) (a := 2) (by norm_num)
    (s := s) (by linarith)
  rwa [hs, show (44:ℝ)-2 = (42:ℕ) by norm_num, Real.rpow_natCast] at h

end OMA.StageThreeCubicDirichlet

#print axioms OMA.StageThreeCubicDirichlet.truncation
#print axioms OMA.StageThreeCubicDirichlet.truncation_8192
