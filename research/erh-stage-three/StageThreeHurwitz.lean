import StageThreeEulerCell
import Mathlib.Analysis.PSeries

/-! A finite approximation to the Hurwitz series on the half-plane of convergence. -/
noncomputable section
namespace OMA.StageThreeHurwitz
open Complex Filter Set MeasureTheory
open scoped Topology

/-- The signed rising product, i.e. the coefficient of the real-variable derivative. -/
def signedProduct (s : ℂ) : ℕ → ℂ
  | 0 => 1
  | k+1 => signedProduct s k * (-s - (k:ℂ))

def powerDeriv (s : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  signedProduct s k * (x:ℂ)^(-s - (k:ℂ))

private theorem powerDeriv_hasDeriv {s : ℂ} (hs : 1 < s.re) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerDeriv s k) (powerDeriv s (k+1) x) x := by
  have he : -s - (k:ℂ) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [sub_re, neg_re, natCast_re, zero_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ((hasDerivAt_ofReal_cpow_const hx.ne' he).const_mul _).congr_deriv ?_
  simp only [powerDeriv, signedProduct, Nat.cast_succ, ← mul_assoc]
  congr 2
  ring

def value (s : ℂ) (x : ℝ) : ℂ := (x:ℂ)^(-s)

def primitive (s : ℂ) (x : ℝ) : ℂ := (x:ℂ)^(1-s) / (1-s)

private theorem primitive_hasDeriv {s : ℂ} (hs : 1 < s.re) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive s) (value s x) x := by
  have he : (1:ℂ)-s ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [sub_re, one_re, zero_re] at h'
    linarith
  refine ((hasDerivAt_ofReal_cpow_const hx.ne' he).div_const _).congr_deriv ?_
  rw [show (1:ℂ)-s-1 = -s by ring, mul_div_cancel_left₀ _ he]
  rfl

/-- The endpoint terms of the summation formula at the omitted first argument. -/
def endpoint (s : ℂ) (x : ℝ) : ℂ :=
  -primitive s x + value s x / 2 - powerDeriv s 1 x / 12 +
    powerDeriv s 3 x / 720 - powerDeriv s 5 x / 30240

def remainderShape (s : ℂ) (x : ℝ) : ℝ := x ^ (-s.re - 5) / (s.re+5)

private theorem shape_hasDeriv {s : ℂ} (hs : 1 < s.re) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (remainderShape s) (-(x ^ (-s.re - 6))) x := by
  refine ((Real.hasDerivAt_rpow_const (p := -s.re-5) (Or.inl hx.ne')).div_const _).congr_deriv ?_
  rw [show -(s.re)-5-1 = -s.re-6 by ring, show -s.re-5 = -(s.re+5) by ring,
    neg_mul, neg_div, mul_div_cancel_left₀ _ (by linarith : s.re+5 ≠ 0)]

private theorem local_bound {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 0 < a) :
    ‖value s a - (endpoint s a - endpoint s (a+1))‖ ≤
      (‖signedProduct s 6‖ / 30240) * (remainderShape s a - remainderShape s (a+1)) := by
  have hpos {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 < a+t := add_pos_of_pos_of_nonneg ha ht.1
  have add_deriv (t : ℝ) : HasDerivAt (fun x : ℝ => a+x) 1 t := (hasDerivAt_id t).const_add a
  have h (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun x => powerDeriv s k (a+x)) (powerDeriv s (k+1) (a+t)) t := by
    simpa only [one_smul, Function.comp_def] using
      (powerDeriv_hasDeriv hs k (hpos ht)).scomp t (add_deriv t)
  have hcont (k : ℕ) : ContinuousOn (fun x => powerDeriv s k (a+x)) (Icc (0:ℝ) 1) :=
    fun t ht => (h k t ht).continuousAt.continuousWithinAt
  have hid := StageThreeEulerCell.unit (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (hcont 6)
  have zero_value (x : ℝ) : powerDeriv s 0 x = value s x := by simp [powerDeriv, signedProduct, value]
  simp only [zero_value, add_zero] at hid
  have hprim (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x => primitive s (a+x)) (value s (a+t)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    simpa only [one_smul, Function.comp_def] using
      (primitive_hasDeriv hs (hpos ht)).scomp t (add_deriv t)
  have hvc : ContinuousOn (fun t => value s (a+t)) (Icc 0 1) := by
    simpa only [zero_value] using hcont 0
  have hprimeq := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    (hvc.intervalIntegrable_of_Icc zero_le_one)
  have he : value s a - (endpoint s a - endpoint s (a+1)) =
      -(∫ t in (0:ℝ)..1, StageThreeEulerCell.b6 t • powerDeriv s 6 (a+t)) := by
    rw [hprimeq] at hid
    simp only [add_zero, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] at hid
    unfold endpoint
    linear_combination hid
  let g (t : ℝ) := (a+t) ^ (-s.re-6)
  have hgc : ContinuousOn g (Icc (0:ℝ) 1) := by
    intro t ht
    exact ((Real.continuousAt_rpow_const (a+t) _ (Or.inl (hpos ht).ne')).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  let c : ℝ := ‖signedProduct s 6‖ / 30240
  have hgi : IntervalIntegrable g volume 0 1 := hgc.intervalIntegrable_of_Icc zero_le_one
  rw [he, norm_neg]
  have hb := intervalIntegral.norm_integral_le_of_norm_le (f := fun t =>
      StageThreeEulerCell.b6 t • powerDeriv s 6 (a+t)) (g := fun t => c*g t)
      (by norm_num : (0:ℝ) ≤ 1) (Eventually.of_forall fun t ht => ?_) (hgi.const_mul c)
  · rw [intervalIntegral.integral_const_mul] at hb
    have hshape (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun x => -remainderShape s (a+x)) (g t) t := by
      rw [uIcc_of_le zero_le_one] at ht
      simpa only [g, neg_neg, mul_one, Function.comp_def, Pi.neg_apply] using
        ((shape_hasDeriv hs (hpos ht)).neg.comp t (add_deriv t))
    rwa [intervalIntegral.integral_eq_sub_of_hasDerivAt hshape hgi, add_zero, neg_sub_neg] at hb
  · have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [norm_smul, powerDeriv, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hpos ht'),
      sub_re, neg_re, natCast_re, Real.norm_eq_abs]
    change |StageThreeEulerCell.b6 t| * (‖signedProduct s 6‖ * g t) ≤ c*g t
    have hle := mul_le_mul_of_nonneg_right (StageThreeEulerCell.kernel_bound ht')
      (mul_nonneg (norm_nonneg (signedProduct s 6)) (Real.rpow_nonneg (hpos ht').le (-s.re-6)))
    calc
      _ ≤ (1/30240) * (‖signedProduct s 6‖ * g t) := hle
      _ = c * g t := by dsimp [c]; ring

private theorem value_summable {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => value s (a+n)) := by
  apply Summable.of_norm
  rw [← summable_nat_add_iff 1]
  have h := (Real.summable_nat_rpow (p := -s.re)).mpr (by linarith)
  apply ((summable_nat_add_iff 1).mpr h).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  have hp : 0 < ((n+1:ℕ):ℝ) := by positivity
  have he : 0 < a + ((n+1:ℕ):ℝ) := add_pos ha hp
  rw [value, Complex.norm_cpow_eq_rpow_re_of_pos he, neg_re]
  exact Real.rpow_le_rpow_of_nonpos hp (by linarith) (by linarith)

private theorem cpow_zero {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun x : ℝ => (x:ℂ)^z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h : Tendsto (fun x : ℝ => x ^ z.re) atTop (𝓝 0) := by
    simpa only [neg_neg] using (tendsto_rpow_neg_atTop (show 0 < -z.re by linarith))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (Complex.norm_cpow_eq_rpow_re_of_pos hx z).symm

private theorem endpoint_zero {s : ℂ} (hs : 1 < s.re) :
    Tendsto (endpoint s) atTop (𝓝 0) := by
  have hprim : Tendsto (primitive s) atTop (𝓝 0) := by
    unfold primitive
    simpa only [zero_div] using
      (cpow_zero (z := 1-s) (by simp only [sub_re, one_re]; linarith)).div_const (1-s)
  have hv : Tendsto (value s) atTop (𝓝 0) := cpow_zero (by simp only [neg_re]; linarith)
  have hd (k : ℕ) : Tendsto (powerDeriv s k) atTop (𝓝 0) := by
    unfold powerDeriv
    simpa only [mul_zero] using (cpow_zero (z := -s-(k:ℂ))
      (by simp only [sub_re,neg_re,natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k])).const_mul
      (signedProduct s k)
  unfold endpoint
  simpa only [neg_zero, zero_div, add_zero, sub_zero] using
    (((hprim.neg.add (hv.div_const 2)).sub ((hd 1).div_const 12)).add
      ((hd 3).div_const 720)).sub ((hd 5).div_const 30240)

theorem tail_sum {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 0 < a) :
    ‖(∑' n : ℕ, value s (a+n)) - endpoint s a‖ ≤
      (‖signedProduct s 6‖ / 30240) * remainderShape s a := by
  let c : ℝ := ‖signedProduct s 6‖ / 30240
  have hc : 0 ≤ c := by positivity
  let sum (m : ℕ) := ∑ n ∈ Finset.range m, value s (a+n)
  have hfinite (m : ℕ) : ‖sum m - (endpoint s a - endpoint s (a+m))‖ ≤
      c * (remainderShape s a - remainderShape s (a+m)) := by
    induction m with
    | zero => simp [sum]
    | succ m ih =>
      have hAm : 0 < a+(m:ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _)
      have hloc := local_bound hs hAm
      rw [show a+(↑(m+1):ℝ) = a+(m:ℝ)+1 by push_cast; ring]
      simp only [sum, Finset.sum_range_succ]
      have he : (∑ n ∈ Finset.range m, value s (a+n)) + value s (a+m) -
          (endpoint s a - endpoint s (a+m+1)) =
        (sum m - (endpoint s a - endpoint s (a+m))) +
          (value s (a+m) - (endpoint s (a+m) - endpoint s (a+m+1))) := by unfold sum; abel
      rw [he]
      exact (norm_add_le _ _).trans ((add_le_add ih hloc).trans_eq (by ring))
  have ht : Tendsto (fun m : ℕ => endpoint s (a+m)) atTop (𝓝 0) :=
    (endpoint_zero hs).comp (tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop)
  have hsum := (value_summable hs ha).tendsto_sum_tsum_nat
  apply le_of_tendsto' (x := atTop) (f := fun m : ℕ => ‖sum m - (endpoint s a - endpoint s (a+m))‖)
  · simpa only [sub_zero] using (hsum.sub (tendsto_const_nhds.sub ht)).norm
  · intro m
    have hh : 0 ≤ remainderShape s (a+m) := by
      unfold remainderShape
      exact div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
    exact (hfinite m).trans (mul_le_mul_of_nonneg_left (sub_le_self _ hh) hc)

/-- Split after the first N terms and apply the tail formula at the first omitted term. -/
theorem approximation_error {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ‖(∑' n : ℕ, value s (a+n)) -
      ((∑ n ∈ Finset.range N, value s (a+n)) + endpoint s (a+N))‖ ≤
      (‖signedProduct s 6‖ / 30240) * remainderShape s (a+N) := by
  rw [← (value_summable hs ha).sum_add_tsum_nat_add N, add_sub_add_left_eq_sub]
  have he : (fun n : ℕ => value s (a + (↑(n + N):ℝ))) = fun n : ℕ => value s (a+(N:ℝ)+n) := by
    funext n
    rw [Nat.cast_add]
    congr 1
    ring
  rw [he]
  exact tail_sum hs (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg N))

end OMA.StageThreeHurwitz

#print axioms OMA.StageThreeHurwitz.tail_sum
#print axioms OMA.StageThreeHurwitz.approximation_error
