import StageThreeApproximationBoxes

/-! Round the full normalized logarithm power once, including its factorial and power denominator. -/
noncomputable section
namespace OMA.StageThreeRatioBoxes
open Finset StageThreeFixed StageThreeFiniteTaylor StageThreeSeriesBoxes

private def positive (logBounds : Box) (a b k j : ℕ) : Box :=
  let d := scale^j * (j.factorial:ℤ) * (a:ℤ)^k
  let weight := (b:ℤ)^k
  ⟨scale*(weight*(max 0 logBounds.lo)^j)/d, scale*(weight*(max 0 logBounds.hi)^j)/d+1⟩

/-- On a positive real base below one, the signed logarithm is already nonnegative. -/
def coeffBox (logBounds : Box) (a b k j : ℕ) : Box :=
  if a < b then positive (neg logBounds) a b k j
  else if j % 2 = 0 then positive logBounds a b k j else neg (positive logBounds a b k j)

private theorem positive_sound {logBounds : Box} {a b : ℕ} {x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (h : Contains logBounds x) (k j : ℕ) :
    Contains (positive logBounds a b k j) (x ^ j / ((j.factorial:ℝ)*((a:ℝ)/b)^k)) := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hsi : 0 < scale := by decide
  have hpl : ((max 0 logBounds.lo : ℤ):ℝ) ≤ (scale:ℝ)*x := by
    rw [Int.cast_max, Int.cast_zero]
    exact max_le (mul_nonneg hs.le hx) h.1
  have hpu : (scale:ℝ)*x ≤ ((max 0 logBounds.hi : ℤ):ℝ) := by
    rw [Int.cast_max, Int.cast_zero]
    exact h.2.trans (le_max_right _ _)
  have hlo : (0:ℝ) ≤ ((max 0 logBounds.lo : ℤ):ℝ) := by exact_mod_cast le_max_left 0 _
  have hl := pow_le_pow_left₀ hlo hpl j
  have hu := pow_le_pow_left₀ (mul_nonneg hs.le hx) hpu j
  let d : ℤ := scale^j*(j.factorial:ℤ)*(a:ℤ)^k
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hB : (0:ℝ) < b := by exact_mod_cast hb
  have hbpow := pow_nonneg hB.le k
  have he : (scale:ℝ)*((b:ℝ)^k*((scale:ℝ)*x)^j) / (d:ℝ) =
      (scale:ℝ)*(x^j/((j.factorial:ℝ)*((a:ℝ)/b)^k)) := by
    simp only [d,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_pow,div_pow]
    have hA : (0:ℝ) < a := by exact_mod_cast ha
    have hN : (j.factorial:ℝ) ≠ 0 := by positivity
    field_simp [hs.ne', hA.ne', hB.ne', hN]
  have floor (y : ℤ) :
      ((scale*y/d:ℤ):ℝ) ≤ (scale:ℝ)*((y:ℝ)/d) ∧
      (scale:ℝ)*((y:ℝ)/d) ≤ ((scale*y/d+1:ℤ):ℝ) :=
    StageThreeFixed.ratio_sound y d hd
  change ((scale*((b:ℤ)^k*(max 0 logBounds.lo)^j)/d:ℤ):ℝ) ≤ _ ∧ _ ≤
    ((scale*((b:ℤ)^k*(max 0 logBounds.hi)^j)/d+1:ℤ):ℝ)
  constructor
  · apply (floor _).1.trans
    rw [← he, mul_div_assoc]
    push_cast
    simpa only [Int.cast_max, Int.cast_zero] using
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hl hbpow) hd'.le) hs.le
  · apply le_trans _ (floor _).2
    rw [← he, mul_div_assoc]
    push_cast
    simpa only [Int.cast_max, Int.cast_zero] using
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu hbpow) hd'.le) hs.le

theorem coeffBox_sound {logBounds : Box} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hlog : Contains logBounds (Real.log ((a:ℝ)/b))) (k : ℕ) :
    Sound (coeffBox logBounds a b k) (powerJet ((a:ℝ)/b) k) := by
  intro j
  rw [power_coeff, coeffBox]
  apply sound_real
  have hB : (0:ℝ) < b := Nat.cast_pos.mpr hb
  by_cases hab : a < b
  · rw [if_pos hab]
    have h' : (a:ℝ) ≤ b := by exact_mod_cast hab.le
    exact positive_sound ha hb
      (neg_nonneg.mpr (Real.log_nonpos (by positivity) ((div_le_one hB).mpr h')))
      (neg_sound hlog) k j
  · rw [if_neg hab]
    have h' : (b:ℝ) ≤ a := by exact_mod_cast le_of_not_gt hab
    have h := positive_sound ha hb (Real.log_nonneg ((le_div_iff₀ hB).mpr (by simpa only [one_mul] using h'))) hlog k j
    rw [show (-Real.log ((a:ℝ)/b))^j = (-1:ℝ)^j * Real.log ((a:ℝ)/b)^j by
      rw [← mul_pow, neg_one_mul]]
    by_cases he : j % 2 = 0
    · rw [if_pos he, (Nat.even_iff.mpr he).neg_one_pow, one_mul]
      exact h
    · rw [if_neg he, (Nat.odd_iff.mpr (show j%2=1 by omega)).neg_one_pow, neg_one_mul, neg_div]
      exact neg_sound h

def logRatioWith (logs : ℕ → Box) (a b : ℕ) : Box := add (logs a) (neg (logs b))

private theorem logRatioWith_sound {logs : ℕ → Box} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hl : Contains (logs a) (Real.log a)) (hr : Contains (logs b) (Real.log b)) :
    Contains (logRatioWith logs a b) (Real.log ((a:ℝ)/b)) := by
  rw [Real.log_div (by positivity) (by positivity), sub_eq_add_neg]
  exact add_sound hl (neg_sound hr)

def approximationBoxWith (logs : ℕ → Box) (a b N : ℕ) : BSeries :=
  let p := fun m k => coeffBox (logRatioWith logs m b) m b k
  plus (sums (fun i => p (a+i*b) 2) N) (StageThreeApproximationBoxes.endpointWith (p (a+N*b)))

theorem approximationBoxWith_sound {logs : ℕ → Box} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (N : ℕ)
    (hlog : ∀ m, 0 < m → m ≤ max b (a+N*b) → Contains (logs m) (Real.log m)) :
    Sound (approximationBoxWith logs a b N) (approximationJet ((a:ℝ)/b) N) := by
  have hx (i : ℕ) : ((a+i*b:ℕ):ℝ)/b = (a:ℝ)/b+i := by
    have hB : (b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ hB]
  have hbox (i k : ℕ) (hi : i ≤ N) :
      Sound (coeffBox (logRatioWith logs (a+i*b) b) (a+i*b) b k)
        (powerJet ((a:ℝ)/b+i) k) := by
    rw [← hx]
    have hm : 0 < a+i*b := by omega
    exact coeffBox_sound hm hb (logRatioWith_sound hm hb
      (hlog _ hm ((Nat.add_le_add_left (Nat.mul_le_mul_right b hi) a).trans (le_max_right _ _)))
      (hlog _ hb (le_max_left _ _))) k
  unfold approximationBoxWith approximationJet
  apply plus_sound
  · exact sums_sound fun i hi => hbox i 2 hi.le
  · exact StageThreeApproximationBoxes.endpointWith_sound (fun k => hbox N k le_rfl)

end OMA.StageThreeRatioBoxes

#print axioms OMA.StageThreeRatioBoxes.coeffBox_sound
#print axioms OMA.StageThreeRatioBoxes.approximationBoxWith_sound
