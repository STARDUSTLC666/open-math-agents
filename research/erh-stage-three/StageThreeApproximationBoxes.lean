import StageThreeSeriesBoxes
import StageThreeLogs
import StageThreeFiniteTaylor

/-! Enclose the finite Euler–Maclaurin series at every positive rational starting point. -/
noncomputable section
namespace OMA.StageThreeApproximationBoxes
open Finset StageThreeSeriesBoxes StageThreeFiniteTaylor
open StageThreeFixed (Box integer ratio neg mul)
open StageThreeLogs
open scoped PowerSeries

def powerBox (a b k j : ℕ) : Box :=
  mul (StageThreeFixed.pow (neg (logRatio a b)) j)
    (ratio ((b:ℤ)^k) ((j.factorial:ℤ)*(a:ℤ)^k))

theorem powerBox_sound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    Sound (powerBox a b k) (powerJet ((a:ℝ)/b) k) := by
  intro j
  rw [power_coeff]
  apply sound_real
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  have hB : (0:ℝ) < b := by exact_mod_cast hb
  have hF : (j.factorial:ℝ) ≠ 0 := by positivity
  have hratio : (((b:ℤ)^k : ℤ):ℝ) / (((j.factorial:ℤ)*(a:ℤ)^k : ℤ):ℝ) =
      1 / ((j.factorial:ℝ)*((a:ℝ)/b)^k) := by
    push_cast
    rw [div_pow]
    field_simp [hF,hA.ne',hB.ne']
  unfold powerBox
  rw [div_eq_mul_one_div, ← hratio]
  exact StageThreeFixed.mul_sound
    (StageThreeFixed.pow_sound (StageThreeFixed.neg_sound (logRatio_sound ha hb)) _)
    (StageThreeFixed.ratio_sound _ _ (by positivity))

def riseBox : ℕ → BSeries
  | 0 => one
  | k+1 => times (riseBox k) (minus (constant (integer (-(2+(k:ℤ))))) X)

theorem riseBox_sound (k : ℕ) : Sound (riseBox k) (rise k) := by
  induction k with
  | zero => exact one_sound
  | succ k ih =>
    have h := times_sound ih (minus_sound (constant_sound (enc_integer (-(2+(k:ℤ))))) X_sound)
    simpa [riseBox, rise] using h

def alt (j : ℕ) : ℤ := (-1)^j
def invPlus : BSeries := fun j => integer (alt j)

private theorem inv_eq : (1+(PowerSeries.X:ℂ⟦X⟧))⁻¹ = PowerSeries.mk (fun j => (-1:ℂ)^j) := by
  have h : PowerSeries.constantCoeff (1+(PowerSeries.X:ℂ⟦X⟧)) ≠ 0 := by simp
  symm
  suffices hv : PowerSeries.mk (fun j => (-1:ℂ)^j) * (1+PowerSeries.X) = 1 by
    simpa using (PowerSeries.eq_mul_inv_iff_mul_eq h).2 hv
  ext j
  cases j with
  | zero => simp [mul_add]
  | succ j =>
    simp [mul_add, PowerSeries.coeff_succ_mul_X, pow_succ]

theorem invPlus_sound : Sound invPlus (1+(PowerSeries.X:ℂ⟦X⟧))⁻¹ := by
  intro j
  rw [inv_eq, PowerSeries.coeff_mk]
  simpa [invPlus,alt] using enc_integer (alt j)

def endpointWith (p : ℕ → BSeries) : BSeries :=
  minus
    (plus
      (minus
        (plus (times (p 1) invPlus) (scaleBy (ratio 1 2) (p 2)))
        (scaleBy (ratio 1 12) (times (riseBox 1) (p 3))))
      (scaleBy (ratio 1 720) (times (riseBox 3) (p 5))))
    (scaleBy (ratio 1 30240) (times (riseBox 5) (p 7)))

theorem endpointWith_sound {p : ℕ → BSeries} {x : ℝ}
    (hp : ∀ k, Sound (p k) (powerJet x k)) : Sound (endpointWith p) (epJet x) := by
  simpa only [endpointWith, epJet, Int.cast_ofNat, Int.cast_one] using
    minus_sound (plus_sound (minus_sound (plus_sound (times_sound (hp 1)
    invPlus_sound) (scaleBy_sound (enc_ratio 1 2 (by decide)) (hp 2)))
    (scaleBy_sound (enc_ratio 1 12 (by decide)) (times_sound (riseBox_sound 1) (hp 3))))
    (scaleBy_sound (enc_ratio 1 720 (by decide)) (times_sound (riseBox_sound 3) (hp 5))))
    (scaleBy_sound (enc_ratio 1 30240 (by decide)) (times_sound (riseBox_sound 5) (hp 7)))

def epBox (a b : ℕ) : BSeries := endpointWith (powerBox a b)

theorem epBox_sound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Sound (epBox a b) (epJet ((a:ℝ)/b)) := endpointWith_sound (powerBox_sound ha hb)

def approximationBox (a b N : ℕ) : BSeries :=
  plus (sums (fun i => powerBox (a+i*b) b 2) N) (epBox (a+N*b) b)

theorem approximationBox_sound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    Sound (approximationBox a b N) (approximationJet ((a:ℝ)/b) N) := by
  have hh (i : ℕ) : ((a+i*b : ℕ):ℝ)/(b:ℝ) = (a:ℝ)/b+i := by
    have hB : (0:ℝ) < b := by exact_mod_cast hb
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ hB.ne']
  unfold approximationBox approximationJet
  apply plus_sound
  · apply sums_sound
    intro i _
    rw [← hh]
    exact powerBox_sound (by omega) hb 2
  · rw [← hh]
    exact epBox_sound (by omega) hb

end OMA.StageThreeApproximationBoxes

#print axioms OMA.StageThreeApproximationBoxes.endpointWith_sound
#print axioms OMA.StageThreeApproximationBoxes.epBox_sound
#print axioms OMA.StageThreeApproximationBoxes.approximationBox_sound
