import StageThreeCubicGrid
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Numerical error bounds uniform in the discriminant and signature of the cubic field. -/
noncomputable section
namespace OMA.StageThreeCubicBounds

open Complex NumberField StageThreeCubicDirichlet StageThreeCubicContour
open NumberField.InfinitePlace
open StageThreeCubicError StageThreeCubicGrid
open scoped Real

variable (K : Type) [Field K] [NumberField K]

private def realBound (m : ℕ) : ℝ := ((m-1).factorial : ℝ) / 3^m

private def complexBound (m : ℕ) : ℝ := 2 * ((2*m-1).factorial : ℝ) / 6^(2*m)

private theorem gamma_nat_norm (m : ℕ) (hm : 0 < m) :
    ‖Gamma (m : ℂ)‖ = ((m-1).factorial : ℝ) := by
  have h : m - 1 + 1 = m := by omega
  have he : ((m : ℕ) : ℂ) = ((m-1 : ℕ) : ℂ) + 1 := by
    exact_mod_cast h.symm
  rw [he, Gamma_nat_eq_factorial, Complex.norm_natCast]

private theorem gammaR_even (m : ℕ) (hm : 0 < m) :
    ‖Gammaℝ ((2*m : ℕ) : ℂ)‖ ≤ realBound m := by
  have harg : ((2*m : ℕ) : ℂ) / 2 = (m : ℂ) := by push_cast; ring
  have hexp : -((2*m : ℕ) : ℂ) / 2 = -(m : ℂ) := by rw [neg_div, harg]
  rw [Gammaℝ_def, harg, norm_mul, gamma_nat_norm m hm,
    norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hexp, neg_re, natCast_re, Real.rpow_neg Real.pi_nonneg,
    Real.rpow_natCast, inv_mul_eq_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr
  exact Real.pi_gt_three.le

private theorem gammaC_even (m : ℕ) (hm : 0 < m) :
    ‖Gammaℂ ((2*m : ℕ) : ℂ)‖ ≤ complexBound m := by
  have hp : 0 < 2*Real.pi := by positivity
  rw [Gammaℂ_def, norm_mul, norm_mul, norm_ofNat,
    show (2:ℂ)*Real.pi = ((2*Real.pi : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos hp, neg_re, natCast_re, Real.rpow_neg hp.le,
    Real.rpow_natCast, gamma_nat_norm (2*m) (by omega)]
  rw [show 2 * ((2 * Real.pi) ^ (2*m))⁻¹ * ((2*m-1).factorial : ℝ) =
      2 * ((2*m-1).factorial : ℝ) / (2*Real.pi)^(2*m) by rw [div_eq_mul_inv]; ring]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr
  linarith [Real.pi_gt_three]

private def archBound (m : ℕ) : ℝ :=
  823^m * max (realBound m ^ 3) (realBound m * complexBound m)

private theorem arch_even (hd : (discr K).natAbs ≤ 823) (hdeg : Module.finrank ℚ K = 3)
    (m : ℕ) (hm : 0 < m) :
    ‖arch K ((2*m : ℕ) : ℂ)‖ ≤ archBound m := by
  have hdpos : (0 : ℝ) < (discr K).natAbs :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have he : ‖exp (((2*m : ℕ) : ℂ) * (Real.log (discr K).natAbs / 2 : ℝ))‖ ≤
      (823 : ℝ)^m := by
    rw [norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, natCast_re,
      show ((2*m : ℕ) : ℝ) * (Real.log (discr K).natAbs / 2) =
        (m : ℝ) * Real.log (discr K).natAbs by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hdpos]
    gcongr
    exact_mod_cast hd
  have hsig := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [hdeg] at hsig
  have hc : nrComplexPlaces K = 0 ∨ nrComplexPlaces K = 1 := by omega
  have hR := gammaR_even m hm
  have hC := gammaC_even m hm
  simp only [arch, norm_mul, norm_pow]
  unfold archBound
  rcases hc with hc | hc
  · have hr : nrRealPlaces K = 3 := by omega
    rw [hr, hc, pow_zero, mul_one]
    exact mul_le_mul he ((pow_le_pow_left₀ (norm_nonneg _) hR _).trans (le_max_left _ _))
      (by positivity) (by positivity)
  · have hr : nrRealPlaces K = 1 := by omega
    rw [hr, hc, pow_one, pow_one, mul_assoc]
    exact mul_le_mul he ((mul_le_mul hR hC (norm_nonneg _)
      ((norm_nonneg _).trans hR)).trans (le_max_right _ _)) (by positivity) (by positivity)

private theorem exp_upper {x : ℝ} (n : ℕ) (h : x ≤ n) :
    Real.exp x ≤ (11/4 : ℝ)^n := by
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_one_lt_d9.le.trans (by norm_num)) _

private theorem exp_neg_upper {x : ℝ} (n : ℕ) (h : x ≤ -(n : ℝ)) :
    Real.exp x ≤ (3/8 : ℝ)^n := by
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [Real.exp_neg, show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul, ← inv_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact inv_le_comm₀ (by positivity) (by norm_num) |>.mpr
    ((by norm_num : (3/8 : ℝ)⁻¹ ≤ 2.7182818283).trans Real.exp_one_gt_d9.le)

private theorem line_scale_even (hd : (discr K).natAbs ≤ 823)
    (hdeg : Module.finrank ℚ K = 3) (m n : ℕ) (hm : 2 ≤ m)
    (hn : (((2*m : ℕ) : ℝ)+2)^2/32 + 1/32 ≤ n) :
    lineScale K (2*m : ℕ) ≤ archBound m * (11/4)^n / (((2*m : ℕ) : ℝ)-3) := by
  have hx : (3 : ℝ) < ((2*m : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 < 2*m)
  have ha := arch_even K hd hdeg m (by omega)
  have he := exp_upper n (by linarith : ((((2*m : ℕ) : ℝ)+2)^2+1)/32 ≤ n)
  unfold lineScale
  rw [Complex.ofReal_natCast]
  exact div_le_div_of_nonneg_right
    (mul_le_mul ha he (Real.exp_nonneg _) ((norm_nonneg _).trans ha)) (sub_pos.mpr hx).le

private theorem line_mass_even (hd : (discr K).natAbs ≤ 823)
    (hdeg : Module.finrank ℚ K = 3) (m n : ℕ) (hm : 2 ≤ m)
    (hn : (((2*m : ℕ) : ℝ)+2)^2/32 + 1/32 ≤ n) :
    lineMass K (2*m : ℕ) ≤ archBound m * (11/4)^n / (((2*m : ℕ) : ℝ)-3) *
      ((((2*m : ℕ) : ℝ))^2+128) * 23 := by
  have hs : Real.sqrt (Real.pi / (1/128)) ≤ 23 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hl := line_scale_even K hd hdeg m n hm hn
  have hx : (3 : ℝ) < ((2*m : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 < 2*m)
  have h0 : 0 ≤ lineScale K (2*m : ℕ) := by
    unfold lineScale
    exact div_nonneg (by positivity) (sub_pos.mpr hx).le
  have hpos := h0.trans hl
  unfold lineMass
  gcongr

private theorem tail_ratio : Real.exp (-9/20) / (1-Real.exp (-9/20)) ≤ 3 := by
  have hp : (4/3 : ℝ) ≤ Real.exp (9/20) := by linarith [Real.add_one_le_exp (9/20 : ℝ)]
  have hn : Real.exp (-9/20) ≤ 3/4 := by
    rw [show (-9/20 : ℝ) = -(9/20) by ring, Real.exp_neg]
    apply (inv_le_comm₀ (by positivity) (by norm_num)).2
    norm_num
    exact hp
  apply (div_le_iff₀ (by linarith)).2
  linarith

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- With discriminant at most 823 and absolute Dirichlet mass at most eight,
the contour approximation has at most two to the minus 120 error on the unit disk. -/
theorem xi_error_bound (hd : (discr K).natAbs ≤ 823) (hdeg : Module.finrank ℚ K = 3)
    (hm : mass K 2 ≤ 8) : xiErrorBound K ≤ 1/2^120 := by
  have h0 : 0 ≤ mass K 2 := tsum_nonneg (fun _ => norm_nonneg _)
  have h4 : lineMass K 4 ≤ 2^25 := (line_mass_even K hd hdeg 2 2 (by decide) (by norm_num)).trans
    (by norm_num [archBound, realBound, complexBound, max_def, Nat.factorial])
  have h10 : lineScale K 10 ≤ 2^44 := (line_scale_even K hd hdeg 5 5 (by decide) (by norm_num)).trans
    (by norm_num [archBound, realBound, complexBound, max_def, Nat.factorial])
  have h16 : lineMass K 16 ≤ 2^103 := (line_mass_even K hd hdeg 8 11 (by decide) (by norm_num)).trans
    (by norm_num [archBound, realBound, complexBound, max_def, Nat.factorial])
  have h44 : lineMass K 44 ≤ 2^200 * 2^215 := (line_mass_even K hd hdeg 22 67 (by decide) (by norm_num)).trans
    (by norm_num [archBound, realBound, complexBound, max_def, Nat.factorial])
  have e162 : Real.exp (-162) ≤ 1/2^225 :=
    (exp_neg_upper 162 (by norm_num)).trans (by norm_num)
  have e180 : Real.exp (-60*Real.pi) ≤ 1/2^250 :=
    (exp_neg_upper 180 (by norm_num; linarith [Real.pi_gt_three])).trans (by norm_num)
  have hmax : max (lineMass K 4) (lineMass K 16) ≤ 2^103 :=
    max_le (h4.trans (by norm_num)) h16
  have hq : Real.exp (-60*Real.pi) / (1-Real.exp (-60*Real.pi)) ≤ 2 * (1/2^250) := by
    have hsmall := e180.trans (by norm_num : 1/2^250 ≤ (1/2 : ℝ))
    calc
      Real.exp (-60*Real.pi) / (1-Real.exp (-60*Real.pi)) ≤ (1/2^250) / (1/2 : ℝ) := by
        apply div_le_div₀ (by positivity) e180 (by norm_num)
        linarith
      _ = _ := by ring
  have ht : gridTailBound K ≤ (1/5) * (2 * ((2^44 : ℝ) * 8 * (10^2+128)) *
      (1/2^225) * 3) := by
    unfold gridTailBound
    rw [mul_div_assoc]
    gcongr
    exact div_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by norm_num)))
    exact tail_ratio
  have hgrid : gridBound K ≤ (1/5) * (2 * ((2^44 : ℝ) * 8 * (10^2+128)) *
      (1/2^225) * 3) + 2 * ((2^103 : ℝ) * 8 * (2 * (1/2^250))) := by
    unfold gridBound
    rw [mul_div_assoc]
    gcongr
    exact div_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])))
  have hdir : lineMass K 44 * (mass K 2 / (8192 : ℝ)^42) ≤
      (2^200 * 2^215) * (8 / (8192:ℝ)^42) := by
    gcongr
  change (gridBound K + lineMass K 44 * (mass K 2 / (8192 : ℝ)^42)) / Real.pi ≤ _
  apply (div_le_iff₀ Real.pi_pos).2
  refine (add_le_add hgrid hdir).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left Real.pi_gt_three.le (by positivity)
    : (1/2^120:ℝ)*3 ≤ _)
  norm_num

end OMA.StageThreeCubicBounds

#print axioms OMA.StageThreeCubicBounds.xi_error_bound
