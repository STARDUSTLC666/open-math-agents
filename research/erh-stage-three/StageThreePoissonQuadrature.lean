import StageThreeStripFourier

/-! The trapezoidal error on an infinite grid from geometric Fourier bounds. -/
noncomputable section
namespace OMA.StageThreePoissonQuadrature

open Complex MeasureTheory Set Filter Asymptotics
open DedekindMellin (StripDecay)
open StageThreeCubicError (line line_re line_im)
open StageThreeStripFourier (norm_fourier_le)
open scoped Real FourierTransform Topology

/-- Poisson summation reduces the unit grid error to the nonzero Fourier frequencies. -/
theorem unit_grid_error {f : ℝ → ℂ} (hc : Continuous f)
    (hf : f =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-2 : ℝ)))
    {A q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ n : ℤ, ‖𝓕 f (n : ℝ)‖ ≤ A * q ^ n.natAbs) :
    ‖(∑' n : ℤ, f n) - ∫ t : ℝ, f t‖ ≤ 2 * (A*q/(1-q)) := by
  let a (n : ℤ) := 𝓕 f (n : ℝ)
  let P (n : ℕ) := a (n : ℤ)
  let N (n : ℕ) := a (-((n+1 : ℕ) : ℤ))
  have hg : Summable (fun n : ℕ => A * q ^ n) := (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hgs : Summable (fun n : ℕ => A * q ^ (n+1)) := (summable_nat_add_iff 1).2 hg
  have hp (n : ℕ) : ‖P n‖ ≤ A*q^n := by
    simpa only [P, a, Int.natAbs_natCast] using hbound (n : ℤ)
  have hn (n : ℕ) : ‖N n‖ ≤ A*q^(n+1) := by
    simpa only [N, a, Int.natAbs_neg, Int.natAbs_natCast] using hbound (-((n+1 : ℕ) : ℤ))
  have hpAbs := Summable.of_nonneg_of_le (fun n => norm_nonneg (P n)) hp hg
  have hnAbs := Summable.of_nonneg_of_le (fun n => norm_nonneg (N n)) hn hgs
  have hpSum := hpAbs.of_norm
  have hnSum := hnAbs.of_norm
  have haSum : Summable a :=
    Summable.of_nat_of_neg_add_one hpSum
      (by simpa only [N, Int.natCast_add, Int.natCast_one] using hnSum)
  have hpoisson : (∑' n : ℤ, f n) = ∑' n : ℤ, a n := by
    simpa [a, fourier_coe_apply] using Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
      hc (b := 2) (by norm_num) hf haSum (0 : ℝ)
  have hsum : (∑' n : ℤ, a n) = (∑' n : ℕ, P n) + ∑' n : ℕ, N n := by
    simpa only [P, N, Int.natCast_add, Int.natCast_one] using
      tsum_of_nat_of_neg_add_one hpSum
        (by simpa only [N, Int.natCast_add, Int.natCast_one] using hnSum)
  have hp0 : (∑' n : ℕ, P n) = a 0 + ∑' n : ℕ, P (n+1) := by
    simpa [P] using (hpSum.sum_add_tsum_nat_add 1).symm
  have h0 : a 0 = ∫ t : ℝ, f t := by
    simp [a, Real.fourier_real_eq_integral_exp_smul]
  have hgeom : (∑' n : ℕ, A*q^(n+1)) = A*q/(1-q) := by
    calc
      _ = ∑' n : ℕ, (A*q)*q^n := by
        apply tsum_congr
        intro n
        rw [pow_succ]
        ring
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  have hps : Summable (fun n : ℕ => ‖P (n+1)‖) := (summable_nat_add_iff 1).2 hpAbs
  have hpErr : ‖∑' n : ℕ, P (n+1)‖ ≤ A*q/(1-q) :=
    (norm_tsum_le_tsum_norm hps).trans ((hps.tsum_le_tsum (fun n => hp (n+1)) hgs).trans_eq hgeom)
  have hnErr : ‖∑' n : ℕ, N n‖ ≤ A*q/(1-q) :=
    (norm_tsum_le_tsum_norm hnAbs).trans ((hnAbs.tsum_le_tsum hn hgs).trans_eq hgeom)
  rw [hpoisson, hsum, hp0, ← h0, add_assoc, add_sub_cancel_left, two_mul]
  exact (norm_add_le _ _).trans (add_le_add hpErr hnErr)


private theorem fourier_scale (g : ℝ → ℂ) {h : ℝ} (hh : 0 < h) (w : ℝ) :
    𝓕 (fun t : ℝ => g (h*t)) w = h⁻¹ • 𝓕 g (w/h) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  let k (v : ℝ) : ℂ := exp (↑(-2 * Real.pi * v * (w/h)) * I) • g v
  have e : (fun t : ℝ => exp (↑(-2 * Real.pi * t * w) * I) • g (h*t)) =
      fun t : ℝ => k (h*t) := by
    funext t
    have ht : -2 * Real.pi * t * w = -2 * Real.pi * (h*t) * (w/h) := by
      field_simp
    dsimp only [k]
    rw [ht]
  rw [e, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hh)]

private theorem grid_decay {F : ℂ → ℂ} {a b x h : ℝ} (hh : 0 < h)
    (hx : x ∈ Icc a b) (hD : StripDecay a b F) :
    (fun t : ℝ => F (line x (h*t))) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-2 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := hD
  refine (IsBigOWith.of_bound (c := C/h^2) ?_).isBigO
  have hne : ∀ᶠ t : ℝ in cocompact ℝ, t ≠ 0 := by
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    exact ⟨eventually_ne_atBot 0, eventually_ne_atTop 0⟩
  filter_upwards [hne] with t ht
  have hz := hb (line x (h*t)) (by simpa)
  rw [line_im] at hz
  have hsq := sq_pos_of_ne_zero (mul_ne_zero hh.ne' ht)
  have hf : ‖F (line x (h*t))‖ ≤ C / (h*t)^2 := by
    apply (le_div_iff₀ hsq).2
    nlinarith only [hz, norm_nonneg (F (line x (h*t)))]
  have he : |t| ^ (-2 : ℝ) = (t^2)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs]
  exact hf.trans_eq (by
    rw [he, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring)

/-- The infinite trapezoidal rule with arbitrary positive step on a symmetric strip. -/
theorem trapezoid_error {F : ℂ → ℂ} {x r h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hd : ∀ z : ℂ, z.re ∈ Icc (x-r) (x+r) → DifferentiableAt ℂ F z)
    (hD : StripDecay (x-r) (x+r) F) :
    ‖h • (∑' n : ℤ, F (line x (h*(n : ℝ)))) - ∫ t : ℝ, F (line x t)‖ ≤
      2 * (max (∫ t : ℝ, ‖F (line (x-r) t)‖) (∫ t : ℝ, ‖F (line (x+r) t)‖) *
        Real.exp (-2 * Real.pi * r / h) / (1-Real.exp (-2 * Real.pi * r / h))) := by
  let f := fun t : ℝ => F (line x (h*t))
  let q := Real.exp (-2 * Real.pi * r / h)
  let M := max (∫ t : ℝ, ‖F (line (x-r) t)‖) (∫ t : ℝ, ‖F (line (x+r) t)‖)
  have hx : x ∈ Icc (x-r) (x+r) := ⟨by linarith, by linarith⟩
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have hp : 0 < 2 * Real.pi * r := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hh
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (hd _ (by simpa using hx)).continuousAt.comp (f := fun t : ℝ => line x (h*t))
      (by unfold line; fun_prop)
  have hn (n : ℤ) : ‖𝓕 f (n : ℝ)‖ ≤ (h⁻¹*M) * q ^ n.natAbs := by
    have H := norm_fourier_le hr.le hd hD ((n : ℝ)/h)
    change _ ≤ Real.exp (-2 * Real.pi * |(n : ℝ)/h| * r) * M at H
    have hscale : 𝓕 f (n : ℝ) = h⁻¹ • 𝓕 (fun v : ℝ => F (line x v)) ((n : ℝ)/h) :=
      fourier_scale (fun v : ℝ => F (line x v)) hh _
    rw [hscale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    refine (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hh.le)).trans_eq ?_
    have he : -2 * Real.pi * |(n : ℝ)/h| * r = (n.natAbs : ℝ) * (-2 * Real.pi * r / h) := by
      rw [abs_div, abs_of_pos hh, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      ring
    rw [he, Real.exp_nat_mul]
    unfold q
    ring
  have e : h • ((∑' n : ℤ, f n) - ∫ t : ℝ, f t) =
      h • (∑' n : ℤ, F (line x (h*(n : ℝ)))) - ∫ t : ℝ, F (line x t) := by
    have hInt : (∫ t : ℝ, f t) = h⁻¹ • ∫ t : ℝ, F (line x t) := by
      simpa only [f, abs_of_pos (inv_pos.mpr hh)] using
        Measure.integral_comp_mul_left (fun t : ℝ => F (line x t)) h
    rw [smul_sub, hInt, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  have hb := unit_grid_error hc (grid_decay hh hx hD) hq0 hq1 hn
  rw [← e, norm_smul, Real.norm_of_nonneg hh.le]
  calc
    _ ≤ h * (2 * ((h⁻¹*M)*q/(1-q))) := mul_le_mul_of_nonneg_left hb hh.le
    _ = (h*h⁻¹) * (2 * (M*q/(1-q))) := by ring
    _ = 2 * (M*q/(1-q)) := by rw [mul_inv_cancel₀ hh.ne', one_mul]

end OMA.StageThreePoissonQuadrature

#print axioms OMA.StageThreePoissonQuadrature.unit_grid_error
#print axioms OMA.StageThreePoissonQuadrature.trapezoid_error
