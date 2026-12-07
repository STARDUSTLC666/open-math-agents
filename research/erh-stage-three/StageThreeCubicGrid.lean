import StageThreePoissonQuadrature
import StageThreeGaussianGridTail

/-! Apply the strip trapezoidal estimate to the cubic Dirichlet approximant. -/
noncomputable section
namespace OMA.StageThreeCubicGrid

open Complex MeasureTheory NumberField Set
open DedekindMellin (StripBound StripDecay)
open StageThreeCubicDirichlet StageThreeCubicContour StageThreeCubicError
open StageThreeGaussian (gaussian weighted_decay)
open scoped Real

variable (K : Type) [Field K] [NumberField K]

theorem finiteZeta_norm_le (N : ℕ) {z : ℂ} (hz : 2 ≤ z.re) :
    ‖finiteZeta K N z‖ ≤ mass K 2 := by
  let a (n : ℕ) : ℂ := DedekindMellin.coeff K n
  have hS := (DedekindMellin.summable K (s := (2 : ℂ)) (by norm_num)).norm
  unfold finiteZeta
  calc
    _ ≤ ∑ n ∈ Finset.range (N+1), ‖LSeries.term a z n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (N+1), ‖LSeries.term a (2 : ℂ) n‖ :=
      Finset.sum_le_sum fun n _ =>
        LSeries.norm_term_le_of_re_le_re a (s := (2 : ℂ)) (by simpa using hz) n
    _ ≤ mass K 2 := hS.sum_le_tsum (Finset.range (N+1)) (fun n _ => norm_nonneg _)

private theorem finite_strip_diff (N : ℕ) {s z : ℂ} {a : ℝ} (ha : 2 ≤ a)
    (hs : s.re < a) (hz : a ≤ z.re) :
    DifferentiableAt ℂ (rightIntegrand K (finiteZeta K N) s) z := by
  have ht : 0 < z.re := by linarith
  have hn : z-s ≠ 0 := by
    intro e
    have h := congrArg re (sub_eq_zero.mp e)
    linarith
  have hp : DifferentiableAt ℂ (fun v : ℂ => v*(v-1)) z := by fun_prop
  unfold rightIntegrand
  exact ((((hp.mul (arch_diff K ht)).mul (finiteZeta_diff K N z)).mul
    (by unfold gaussian; fun_prop)).div (by fun_prop) hn)

private theorem finite_strip_decay (N : ℕ) {s : ℂ} {a b : ℝ} (ha : 2 ≤ a)
    (hs : s.re < a) : StripDecay a b (rightIntegrand K (finiteZeta K N) s) := by
  obtain ⟨A, hA, hb⟩ := arch_bound K (a := a) (b := b) (by linarith)
  let M := mass K 2
  have hM : 0 ≤ M := tsum_nonneg (fun _ => norm_nonneg _)
  have hpoly (z : ℂ) (hz : z.re ∈ Icc a b) :
      ‖z*(z-1)*arch K z*finiteZeta K N z‖ ≤ (A*M)*(1+‖z‖)^2 := by
    have hz1 : ‖z-1‖ ≤ 1+‖z‖ := by simpa [add_comm] using norm_sub_le z 1
    have hprod : ‖z‖*‖z-1‖ ≤ (1+‖z‖)^2 := by
      rw [pow_two]
      exact mul_le_mul (le_add_of_nonneg_left zero_le_one) hz1 (norm_nonneg _) (by positivity)
    simp only [norm_mul]
    calc
      _ ≤ (1+‖z‖)^2*A*M :=
        mul_le_mul (mul_le_mul hprod (hb z hz) (norm_nonneg _) (by positivity))
          (finiteZeta_norm_le K N (ha.trans hz.1)) (by positivity) (by positivity)
      _ = _ := by ring
  have hinv : StripBound a b (fun z => (z-s)⁻¹) := by
    refine ⟨(a-s.re)⁻¹, by positivity, fun z hz => ?_⟩
    rw [norm_inv, ← one_div, ← one_div]
    apply one_div_le_one_div_of_le (sub_pos.mpr hs)
    have hR : a-s.re ≤ (z-s).re := by rw [sub_re]; linarith [hz.1]
    exact hR.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have e : (fun z => z*(z-1)*arch K z*finiteZeta K N z*gaussian s z*(z-s)⁻¹) =
      rightIntegrand K (finiteZeta K N) s := by
    funext z
    exact (div_eq_mul_inv _ _).symm
  exact e ▸ (weighted_decay (mul_nonneg hA hM) hpoly s).mul_bound hinv

/-- The infinite trapezoidal rule with mesh 1/5 on the line of real part 10. -/
def infiniteGrid (N : ℕ) (s : ℂ) : ℂ :=
  (1/5 : ℝ) • ∑' n : ℤ, rightIntegrand K (finiteZeta K N) s (line 10 ((1/5)*(n : ℝ)))

/-- Discretization error before the infinite grid is cut off. -/
theorem infinite_grid_error (N : ℕ) {s : ℂ} (hs : Center s) :
    ‖infiniteGrid K N s -
        ∫ t : ℝ, rightIntegrand K (finiteZeta K N) s (line 10 t)‖ ≤
      2 * (max (lineMass K 4) (lineMass K 16) * mass K 2 *
        Real.exp (-60*Real.pi) / (1-Real.exp (-60*Real.pi))) := by
  let F := rightIntegrand K (finiteZeta K N) s
  have hsa : s.re < 4 := hs.2.1.trans_lt (by norm_num)
  have hd : ∀ z : ℂ, z.re ∈ Icc (10-6 : ℝ) (10+6 : ℝ) → DifferentiableAt ℂ F z := by
    intro z hz
    exact finite_strip_diff K N (a := 4) (by norm_num) hsa
      (by simpa only [show (10-6 : ℝ) = 4 by norm_num] using hz.1)
  have hD : StripDecay (10-6 : ℝ) (10+6 : ℝ) F := by
    rw [show (10-6 : ℝ) = 4 by norm_num, show (10+6 : ℝ) = 16 by norm_num]
    exact finite_strip_decay K N (by norm_num) hsa
  have h := StageThreePoissonQuadrature.trapezoid_error (F := F)
    (x := 10) (r := 6) (h := 1/5) (by norm_num) (by norm_num) hd hD
  rw [show (10-6 : ℝ) = 4 by norm_num, show (10+6 : ℝ) = 16 by norm_num,
    show -2*Real.pi*6/(1/5) = -60*Real.pi by ring] at h
  have hm : 0 ≤ mass K 2 := tsum_nonneg (fun _ => norm_nonneg _)
  have bound (x : ℝ) (hx : 3 < x) :
      (∫ t : ℝ, ‖F (line x t)‖) ≤ lineMass K x * mass K 2 :=
    integral_norm_rightIntegrand K hs hx hm (fun t =>
      finiteZeta_norm_le K N (by rw [line_re]; linarith))
  have hm' : max (∫ t : ℝ, ‖F (line 4 t)‖) (∫ t : ℝ, ‖F (line 16 t)‖) ≤
      max (lineMass K 4) (lineMass K 16) * mass K 2 := max_le
    ((bound 4 (by norm_num)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm))
    ((bound 16 (by norm_num)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm))
  have he : 0 ≤ 1 - Real.exp (-60*Real.pi) := by
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm' (Real.exp_nonneg _)) he) (by norm_num)


open StageThreeGaussianGridTail (centerSum grid_tail_error)

private def gridSamples (N : ℕ) (s : ℂ) (n : ℤ) : ℂ :=
  rightIntegrand K (finiteZeta K N) s (line 10 ((1/5)*(n : ℝ)))

/-- The trapezoidal sum with 1,441 samples on the integration line. -/
def finiteGrid (N : ℕ) (s : ℂ) : ℂ :=
  (1/5 : ℝ) • centerSum (gridSamples K N s) 720

def gridTailBound : ℝ :=
  (1/5) * (2 * (lineScale K 10 * mass K 2 * (10^2+128)) *
    Real.exp (-162) * Real.exp (-9/20) / (1-Real.exp (-9/20)))

/-- The error from cutting the infinite grid to 1,441 points. -/
theorem finite_grid_tail (N : ℕ) {s : ℂ} (hs : Center s) :
    ‖infiniteGrid K N s - finiteGrid K N s‖ ≤ gridTailBound K := by
  let C := lineScale K 10 * mass K 2 * (10^2+128)
  have hm : 0 ≤ mass K 2 := tsum_nonneg (fun _ => norm_nonneg _)
  have hA : 0 ≤ lineScale K 10 * mass K 2 := by unfold lineScale; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsamp (n : ℤ) :
      ‖gridSamples K N s n‖ ≤ C * Real.exp (-(n : ℝ)^2/3200) := by
    let t : ℝ := (1/5)*(n : ℝ)
    have hF : ‖finiteZeta K N (line 10 t)‖ ≤ mass K 2 :=
      finiteZeta_norm_le K N (by rw [line_re]; norm_num)
    have hz := norm_rightIntegrand K hs (by norm_num : (3:ℝ) < 10) hm hF
    have htail := mul_le_mul_of_nonneg_left (quadratic_gaussian_le 10 t) hA
    refine hz.trans (htail.trans_eq ?_)
    have e : -(1/128 : ℝ)*t^2 = -(n : ℝ)^2/3200 := by dsimp [t]; ring
    rw [e]
    dsimp only [C]
    ring
  have h := grid_tail_error hC hsamp
  unfold infiniteGrid finiteGrid gridTailBound
  change ‖(1/5 : ℝ) • (∑' n : ℤ, gridSamples K N s n) -
    (1/5 : ℝ) • centerSum (gridSamples K N s) 720‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/5)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)
  
def gridBound : ℝ :=
  gridTailBound K +
    2 * (max (lineMass K 4) (lineMass K 16) * mass K 2 *
      Real.exp (-60*Real.pi) / (1-Real.exp (-60*Real.pi)))

theorem finite_grid_error (N : ℕ) {s : ℂ} (hs : Center s) :
    ‖finiteGrid K N s - ∫ t : ℝ, rightIntegrand K (finiteZeta K N) s (line 10 t)‖
      ≤ gridBound K := by
  have ht := finite_grid_tail K N hs
  rw [norm_sub_rev] at ht
  let v := ∫ t : ℝ, rightIntegrand K (finiteZeta K N) s (line 10 t)
  change ‖finiteGrid K N s - v‖ ≤ gridBound K
  rw [show finiteGrid K N s - v = (finiteGrid K N s - infiniteGrid K N s) +
    (infiniteGrid K N s - v) by ring]
  exact (norm_add_le _ _).trans (add_le_add ht (infinite_grid_error K N hs))


open StageThreeGaussian (integrand)

private theorem integrable_finite (N : ℕ) {s : ℂ} (hs : Center s) :
    Integrable (fun t : ℝ => rightIntegrand K (finiteZeta K N) s (line 10 t)) := by
  have h : s.re < 10 := by linarith [hs.2.1]
  apply (finite_strip_decay K N (a := 10) (b := 10) (by norm_num) h).vertical ⟨le_rfl, le_rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  have ht := finite_strip_diff K N (a := 10) (by norm_num) h (z := line 10 t) (by simp)
  exact ht.continuousAt.comp (f := fun y : ℝ => line 10 y) (by unfold line; fun_prop)

private theorem integrable_actual {s : ℂ} (hs : Center s) :
    Integrable (fun t : ℝ => integrand K s (line 10 t)) := by
  have h : s.re < 10 := by linarith [hs.2.1]
  have hn (t : ℝ) : line 10 t - s ≠ 0 := by
    intro e
    have he := congrArg re (sub_eq_zero.mp e)
    rw [line_re] at he
    linarith
  obtain ⟨C, hC, hx⟩ := StageThreeCompletion.strip_bound K 10 10
  have hinv : StripBound 10 10 (fun z => (z-s)⁻¹) := by
    refine ⟨(10-s.re)⁻¹, by positivity, fun z hz => ?_⟩
    rw [norm_inv, ← one_div, ← one_div]
    apply one_div_le_one_div_of_le (sub_pos.mpr h)
    exact (by rw [sub_re]; linarith [hz.1] : 10-s.re ≤ (z-s).re).trans
      ((le_abs_self _).trans (abs_re_le_norm _))
  have hd : StripDecay 10 10 (integrand K s) := by
    have he : (fun z => StageThreeCompletion.xi K z * gaussian s z * (z-s)⁻¹) =
        integrand K s := by
      funext z
      exact (div_eq_mul_inv _ _).symm
    exact he ▸ (weighted_decay hC hx s).mul_bound hinv
  apply hd.vertical ⟨le_rfl, le_rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  have hl : Continuous (fun y : ℝ => line 10 y) := by unfold line; fun_prop
  have hg : Continuous (gaussian s) := by unfold gaussian; fun_prop
  have hx' := ((StageThreeCompletion.entire K).continuous.comp hl).continuousAt (x := t)
  have hg' := (hg.comp hl).continuousAt (x := t)
  unfold integrand
  exact (hx'.mul hg').div ((hl.sub continuous_const).continuousAt (x := t)) (hn t)

private def oneContourError : ℝ :=
  gridBound K + lineMass K 44 * (mass K 2 / (8192 : ℝ)^42)

private theorem one_contour_error {s : ℂ} (hs : Center s) :
    ‖(∫ t : ℝ, integrand K s (line 10 t)) - finiteGrid K 8192 s‖ ≤ oneContourError K := by
  let F := fun t : ℝ => rightIntegrand K (finiteZeta K 8192) s (line 10 t)
  let G := fun t : ℝ => integrand K s (line 10 t)
  have e : (fun t : ℝ => remainder K 8192 s (line 10 t)) = (fun t : ℝ => G t - F t) := by
    funext t
    simp only [F, G, remainder, integrand, rightIntegrand, div_eq_mul_inv]
    ring
  have hInt : (∫ t : ℝ, remainder K 8192 s (line 10 t)) = (∫ t, G t) - ∫ t, F t := by
    rw [e, integral_sub (integrable_actual K hs) (integrable_finite K 8192 hs)]
  have hnorm := shifted_error K hs
  rw [hInt] at hnorm
  have hgrid := finite_grid_error K 8192 hs
  rw [norm_sub_rev] at hgrid
  change ‖(∫ t, G t) - finiteGrid K 8192 s‖ ≤ oneContourError K
  rw [show (∫ t, G t) - finiteGrid K 8192 s =
    ((∫ t, G t) - ∫ t, F t) + ((∫ t, F t) - finiteGrid K 8192 s) by ring]
  exact (norm_add_le _ _).trans
    (by simpa only [oneContourError, add_comm] using add_le_add hnorm hgrid)

/-- The completed Dedekind zeta approximant uses the 1,441 point grid at both centers. -/
def xiApproximation (s : ℂ) : ℂ :=
  (finiteGrid K 8192 s + finiteGrid K 8192 (1-s))/(2*(Real.pi : ℂ))

def xiErrorBound : ℝ := oneContourError K / Real.pi

/-- The analytic approximation error, before instantiating the numerical constants. -/
theorem xi_approximation_error {s : ℂ} (hs : ‖s-2‖ ≤ 1) :
    ‖StageThreeCompletion.xi K s - xiApproximation K s‖ ≤ xiErrorBound K := by
  have hc := centers_of_disk hs
  rw [StageThreeCauchyPole.gaussian_identity K s (by linarith [hc.1.1]) (by linarith [hc.1.2.1])]
  unfold StageThreeCauchyPole.rightIntegral xiApproximation
  let E (w : ℂ) := (∫ t : ℝ, integrand K w (line 10 t)) - finiteGrid K 8192 w
  change ‖(∫ t : ℝ, integrand K s (line 10 t))/(2*(Real.pi : ℂ)) +
    (∫ t : ℝ, integrand K (1-s) (line 10 t))/(2*(Real.pi : ℂ)) -
    (finiteGrid K 8192 s + finiteGrid K 8192 (1-s))/(2*(Real.pi : ℂ))‖ ≤ _
  have he :
      (∫ t : ℝ, integrand K s (line 10 t))/(2*(Real.pi : ℂ)) +
      (∫ t : ℝ, integrand K (1-s) (line 10 t))/(2*(Real.pi : ℂ)) -
      (finiteGrid K 8192 s + finiteGrid K 8192 (1-s))/(2*(Real.pi : ℂ)) =
      (E s + E (1-s))/(2*(Real.pi : ℂ)) := by unfold E; ring
  have hn : ‖(2 : ℂ)*Real.pi‖ = 2*Real.pi := by
    rw [← ofReal_ofNat (n := 2), ← ofReal_mul, Complex.norm_of_nonneg (by positivity)]
  rw [he, norm_div, hn]
  calc
    _ ≤ (oneContourError K + oneContourError K)/(2*Real.pi) :=
      div_le_div_of_nonneg_right ((norm_add_le _ _).trans
        (add_le_add (one_contour_error K hc.1) (one_contour_error K hc.2))) (by positivity)
    _ = xiErrorBound K := by unfold xiErrorBound; ring

end OMA.StageThreeCubicGrid

#print axioms OMA.StageThreeCubicGrid.finiteZeta_norm_le
#print axioms OMA.StageThreeCubicGrid.infinite_grid_error
#print axioms OMA.StageThreeCubicGrid.finite_grid_tail
#print axioms OMA.StageThreeCubicGrid.finite_grid_error
#print axioms OMA.StageThreeCubicGrid.xi_approximation_error
