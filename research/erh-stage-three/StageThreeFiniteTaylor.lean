import StageThreeTaylor
import StageThreeRationalAnalytic
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! Exact Taylor series of the finite Euler–Maclaurin approximant, centered at two. -/
noncomputable section
namespace OMA.StageThreeFiniteTaylor
open Complex Finset StageThreeTaylor StageThreeHurwitz StageThreeRationalAnalytic
open scoped PowerSeries Topology

local notation "PS" => ℂ⟦X⟧
local notation "ℭ" => PowerSeries.C
local notation "𝑋" => PowerSeries.X

private def powerShift (x : ℝ) (k : ℕ) (h : ℂ) : ℂ := (x:ℂ)^(-(k:ℂ)-h)

private theorem shift_eq {x : ℝ} (hx : 0 < x) (k : ℕ) (h : ℂ) :
    powerShift x k h = ((x:ℂ)^k)⁻¹ * Complex.exp ((-(Real.log x:ℂ))*h) := by
  have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  unfold powerShift
  rw [sub_eq_add_neg, Complex.cpow_add _ _ hn, Complex.cpow_neg _ (k:ℂ), Complex.cpow_natCast,
    Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log hx.le]
  congr 2
  ring

private theorem power_analytic {x : ℝ} (hx : 0 < x) (k : ℕ) :
    AnalyticAt ℂ (powerShift x k) 0 := by
  rw [show powerShift x k = _ from funext (shift_eq hx k)]
  fun_prop

def powerJet (x : ℝ) (k : ℕ) : PS :=
  ℭ (((x:ℂ)^k)⁻¹) * PowerSeries.rescale (-(Real.log x:ℂ)) (PowerSeries.exp ℂ)

private theorem jet_power {x : ℝ} (hx : 0 < x) (k : ℕ) :
    jet 0 (powerShift x k) = powerJet x k := by
  rw [show powerShift x k = _ from funext (shift_eq hx k)]
  rw [StageThreeTaylor.mul (f := fun _ => ((x:ℂ)^k)⁻¹)
    (g := fun h => Complex.exp ((-(Real.log x:ℂ))*h)) analyticAt_const (by fun_prop),
    constant, expLinear, powerJet]

theorem power_coeff (x : ℝ) (k j : ℕ) : PowerSeries.coeff j (powerJet x k) =
    (((-Real.log x)^j / ((j.factorial:ℝ)*x^k) : ℝ):ℂ) := by
  simp [powerJet, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]
  ring

private def riseFn (k : ℕ) (h : ℂ) : ℂ := signedProduct (2+h) k
def rise : ℕ → PS
  | 0 => 1
  | k+1 => rise k * (ℭ (-(2+(k:ℂ))) - 𝑋)

private theorem rise_analytic (k : ℕ) : AnalyticAt ℂ (riseFn k) 0 := by
  induction k with
  | zero => exact analyticAt_const
  | succ k ih => exact ih.mul (by fun_prop : AnalyticAt ℂ (fun h : ℂ => -(2+h)-(k:ℂ)) 0)

private theorem jet_rise (k : ℕ) : jet 0 (riseFn k) = rise k := by
  induction k with
  | zero =>
    change jet 0 (fun _ => (1:ℂ)) = 1
    simp
  | succ k ih =>
    have h : riseFn (k+1) = fun h => riseFn k h * (-(2+(k:ℂ))-h) := by
      funext h
      unfold riseFn
      rw [signedProduct]
      congr 1
      ring
    rw [h, StageThreeTaylor.mul (f := riseFn k) (g := fun h => -(2+(k:ℂ))-h)
      (rise_analytic k) (by fun_prop), ih, rise,
      StageThreeTaylor.sub (f := fun _ => -(2+(k:ℂ))) (g := fun h => h) analyticAt_const (by fun_prop),
      constant, identity]

private theorem jet_one_add : jet 0 (fun h : ℂ => 1+h) = 1+𝑋 := by
  rw [StageThreeTaylor.add (f := fun _ => 1) (g := fun h => h) analyticAt_const (by fun_prop),
    constant, identity, map_one]

private theorem jet_div_const {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (d : ℂ) :
    jet 0 (fun h => f h / d) = ℭ d⁻¹ * jet 0 f := by
  have h : (fun h => f h / d) = fun h => d⁻¹ * f h := by
    funext h; rw [div_eq_mul_inv, mul_comm]
  rw [h, StageThreeTaylor.mul (f := fun _ => d⁻¹) analyticAt_const hf, constant]

private def epFn (x : ℝ) (h : ℂ) : ℂ :=
  powerShift x 1 h / (1+h) + powerShift x 2 h / 2 -
    (riseFn 1 h * powerShift x 3 h) / 12 +
    (riseFn 3 h * powerShift x 5 h) / 720 -
    (riseFn 5 h * powerShift x 7 h) / 30240

def epJet (x : ℝ) : PS :=
  powerJet x 1 * (1+𝑋)⁻¹ + ℭ (1/2) * powerJet x 2 -
    ℭ (1/12) * (rise 1 * powerJet x 3) +
    ℭ (1/720) * (rise 3 * powerJet x 5) -
    ℭ (1/30240) * (rise 5 * powerJet x 7)

private theorem epFn_eq (x : ℝ) (h : ℂ) : epFn x h = endpoint (2+h) x := by
  have h0 : -(2+h) = -(2:ℂ)-h := by ring
  have h1 : 1-(2+h) = -(1:ℂ)-h := by ring
  have he : -((↑x:ℂ)^((1:ℂ)-(2+h))/(1-(2+h))) =
      powerShift x 1 h / (1+h) := by
    rw [powerShift]; norm_num only [Nat.cast_one]
    rw [← h1, show (1:ℂ)-(2+h) = -(1+h) by ring, div_neg]
    rw [show -(1+h) = -(1:ℂ)-h by ring]
    ring
  simp only [epFn, endpoint, primitive, value, powerDeriv, riseFn, powerShift, h0]
  simp only [powerShift, Nat.cast_one] at he
  rw [he]
  norm_num only [Nat.cast_ofNat]
  rw [show -(2:ℂ)-h-1 = -3-h by ring, show -(2:ℂ)-h-3 = -5-h by ring,
    show -(2:ℂ)-h-5 = -7-h by ring]

private theorem jet_ep {x : ℝ} (hx : 0 < x) : jet 0 (epFn x) = epJet x := by
  have hp (k : ℕ) := power_analytic hx k
  have hr (k j : ℕ) : AnalyticAt ℂ (fun h => riseFn k h * powerShift x j h) 0 :=
    (rise_analytic k).mul (hp j)
  have hden : AnalyticAt ℂ (fun h : ℂ => 1+h) 0 := by fun_prop
  have hne : (1:ℂ)+0 ≠ 0 := by norm_num
  have ha : AnalyticAt ℂ (fun h => powerShift x 1 h / (1+h)) 0 := (hp 1).div hden hne
  have hb := (hp 2).div_const (c := (2:ℂ))
  have hc := (hr 1 3).div_const (c := (12:ℂ))
  have hd := (hr 3 5).div_const (c := (720:ℂ))
  have he := (hr 5 7).div_const (c := (30240:ℂ))
  have ja {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
      jet 0 (f+g) = jet 0 f + jet 0 g := StageThreeTaylor.add hf hg
  have js {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
      jet 0 (f-g) = jet 0 f - jet 0 g := StageThreeTaylor.sub hf hg
  change jet 0 ((((fun h => powerShift x 1 h / (1+h)) + (fun h => powerShift x 2 h / 2)) -
    (fun h => riseFn 1 h * powerShift x 3 h / 12) + (fun h => riseFn 3 h * powerShift x 5 h / 720)) -
    (fun h => riseFn 5 h * powerShift x 7 h / 30240)) = epJet x
  unfold epJet
  rw [js (((ha.add hb).sub hc).add hd) he, ja ((ha.add hb).sub hc) hd, js (ha.add hb) hc,
    ja ha hb, StageThreeTaylor.div (f := powerShift x 1)
    (g := fun h => 1+h) (hp 1) hden hne, jet_one_add, jet_power hx]
  rw [jet_div_const (hp 2) 2, jet_div_const (hr 1 3) 12, jet_div_const (hr 3 5) 720, jet_div_const (hr 5 7) 30240]
  rw [StageThreeTaylor.mul (f := riseFn 1) (g := powerShift x 3) (rise_analytic _) (hp _),
    StageThreeTaylor.mul (f := riseFn 3) (g := powerShift x 5) (rise_analytic _) (hp _),
    StageThreeTaylor.mul (f := riseFn 5) (g := powerShift x 7) (rise_analytic _) (hp _)]
  simp only [jet_rise, jet_power hx, one_div]

def approximationJet (a : ℝ) (N : ℕ) : PS :=
  (∑ i ∈ range N, powerJet (a+i) 2) + epJet (a+N)

theorem jet_approximation {a : ℝ} (ha : 0 < a) (N : ℕ) :
    jet 2 (approximation a N) = approximationJet a N := by
  rw [← shift]
  have hs : (fun h => approximation a N (2+h)) =
    fun h => (∑ i ∈ range N, powerShift (a+i) 2 h) + epFn (a+N) h := by
    funext h
    rw [epFn_eq, approximation]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold value powerShift
    norm_num only [Nat.cast_ofNat]
    rw [show -2-h = -(2+h) by ring]
  have hp (i : ℕ) : AnalyticAt ℂ (powerShift (a+i) 2) 0 := power_analytic (by positivity) _
  have ep : AnalyticAt ℂ (epFn (a+N)) 0 := by
    unfold epFn
    have h (k : ℕ) := power_analytic (x := a+N) (by positivity) k
    have hr (k : ℕ) := rise_analytic k
    exact ((((h 1).div (by fun_prop) (by norm_num)).add (h 2).div_const).sub
      ((hr 1).mul (h 3)).div_const).add ((hr 3).mul (h 5)).div_const |>.sub
      ((hr 5).mul (h 7)).div_const
  rw [hs, StageThreeTaylor.add (Finset.analyticAt_fun_sum _ fun i _ => hp i) ep,
    StageThreeTaylor.sum _ _ (fun i _ => hp i), jet_ep (by positivity), approximationJet]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => jet_power (by positivity) _

end OMA.StageThreeFiniteTaylor

#print axioms OMA.StageThreeFiniteTaylor.power_coeff
#print axioms OMA.StageThreeFiniteTaylor.jet_approximation
