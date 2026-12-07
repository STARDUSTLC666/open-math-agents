import StageThreeApproximationBoxes

/-! Direct dyadic interval scores for logarithm powers in the rational row. -/
noncomputable section
namespace OMA.StageThreeRationalFast
open Finset StageThreeSeriesBoxes StageThreeFiniteTaylor
open StageThreeFixed (Box integer ratio neg mul scale Contains)
open StageThreeLogs
open scoped PowerSeries

def positiveCoeff (l : Box) (a k j : ℕ) : Box :=
  let d := scale^j * (j.factorial:ℤ) * (a:ℤ)^k
  ⟨scale*(max 0 l.lo)^j/d, scale*(max 0 l.hi)^j/d+1⟩

def coeffBox (l : Box) (a k j : ℕ) : Box :=
  if j % 2 = 0 then positiveCoeff l a k j else neg (positiveCoeff l a k j)

private theorem positive_sound {l : Box} {a : ℕ} (ha : 0 < a) (h : Contains l (Real.log a)) (k j : ℕ) :
    Contains (positiveCoeff l a k j) (Real.log a ^ j / ((j.factorial:ℝ)*(a:ℝ)^k)) := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hsi : 0 < scale := by decide
  have hlog := Real.log_natCast_nonneg a
  have hpl : ((max 0 l.lo : ℤ):ℝ) ≤ (scale:ℝ)*Real.log a := by
    rw [Int.cast_max, Int.cast_zero]
    exact max_le (mul_nonneg hs.le hlog) h.1
  have hpu : (scale:ℝ)*Real.log a ≤ ((max 0 l.hi : ℤ):ℝ) := by
    rw [Int.cast_max, Int.cast_zero]
    exact h.2.trans (le_max_right _ _)
  have hl := pow_le_pow_left₀ (show (0:ℝ) ≤ ((max 0 l.lo : ℤ):ℝ) by exact_mod_cast le_max_left 0 _) hpl j
  have hu := pow_le_pow_left₀ (mul_nonneg hs.le hlog) hpu j
  let d : ℤ := scale^j*(j.factorial:ℤ)*(a:ℤ)^k
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : (scale:ℝ)*(((scale:ℝ)*Real.log a)^j) / (d:ℝ) =
      (scale:ℝ)*(Real.log a^j/((j.factorial:ℝ)*(a:ℝ)^k)) := by
    simp only [d,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_pow]
    have hA : (0:ℝ) < a := by exact_mod_cast ha
    have hN : (j.factorial:ℝ) ≠ 0 := by positivity
    field_simp [hs.ne', hA.ne', hN]
  have floor (x : ℤ) :
      ((scale*x/d:ℤ):ℝ) ≤ (scale:ℝ)*((x:ℝ)/d) ∧
      (scale:ℝ)*((x:ℝ)/d) ≤ ((scale*x/d+1:ℤ):ℝ) :=
    StageThreeFixed.ratio_sound x d hd
  change ((scale*(max 0 l.lo)^j/d:ℤ):ℝ) ≤ _ ∧ _ ≤
    ((scale*(max 0 l.hi)^j/d+1:ℤ):ℝ)
  constructor
  · apply (floor _).1.trans
    rw [← he, mul_div_assoc]
    push_cast
    simpa only [Int.cast_max, Int.cast_zero] using
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl hd'.le) hs.le
  · apply le_trans _ (floor _).2
    rw [← he, mul_div_assoc]
    push_cast
    simpa only [Int.cast_max, Int.cast_zero] using
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu hd'.le) hs.le

theorem coeffBox_sound {l : Box} {a : ℕ} (ha : 0 < a) (hlog : Contains l (Real.log a)) (k : ℕ) :
    Sound (coeffBox l a k) (powerJet a k) := by
  intro j
  rw [power_coeff, coeffBox]
  apply sound_real
  have h := positive_sound ha hlog k j
  have hpow : (-Real.log a)^j = (-1:ℝ)^j * Real.log a^j := by rw [← mul_pow, neg_one_mul]
  rw [hpow]
  by_cases he : j % 2 = 0
  · rw [if_pos he, (Nat.even_iff.mpr he).neg_one_pow, one_mul]
    exact h
  · rw [if_neg he, (Nat.odd_iff.mpr (show j%2=1 by omega)).neg_one_pow,
      neg_one_mul, neg_div]
    exact StageThreeFixed.neg_sound h

def endpoint (l : Box) (a : ℕ) : BSeries :=
  StageThreeApproximationBoxes.endpointWith (coeffBox l a)

theorem endpoint_sound {l : Box} {a : ℕ} (ha : 0 < a) (hlog : Contains l (Real.log a)) :
    Sound (endpoint l a) (epJet a) :=
  StageThreeApproximationBoxes.endpointWith_sound (coeffBox_sound ha hlog)

def inputBoxes (logBox : ℕ → Box) : BSeries :=
  plus (sums (fun i => coeffBox (logBox i) (1+i) 2) 512) (endpoint (logBox 512) 513)

theorem inputBoxes_sound {logBox : ℕ → Box}
    (hlog : ∀ i < 513, Contains (logBox i) (Real.log ((i:ℝ)+1))) :
    Sound (inputBoxes logBox) (approximationJet 1 512) := by
  unfold inputBoxes approximationJet
  apply plus_sound
  · apply sums_sound
    intro i hi
    have h : Contains (logBox i) (Real.log ((1+i:ℕ):ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hlog i (by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using coeffBox_sound (a := 1+i) (by omega) h 2
  · have hnum : ((513:ℕ):ℝ) = (512:ℝ)+1 := by norm_num
    have hlog' : Contains (logBox 512) (Real.log ((513:ℕ):ℝ)) := by
      rw [hnum]
      exact hlog 512 (by decide)
    rw [show (1:ℝ)+(512:ℕ) = ((513:ℕ):ℝ) by norm_num]
    exact endpoint_sound (a := 513) (by decide) hlog'

end OMA.StageThreeRationalFast

#print axioms OMA.StageThreeRationalFast.coeffBox_sound
#print axioms OMA.StageThreeRationalFast.endpoint_sound
#print axioms OMA.StageThreeRationalFast.inputBoxes_sound
