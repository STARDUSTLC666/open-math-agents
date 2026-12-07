import StageThreeFixed

/-! Outward dyadic bounds for natural and positive rational logarithms. -/
namespace OMA.StageThreeLogs
open StageThreeFixed Finset

private def smallTerm (a b : ℤ) (j : ℕ) : Box :=
  ratio (a^(2*j+1)) (b^(2*j+1)*(2*j+1))

def smallLog (a b : ℤ) : Box :=
  let v := mul (integer 2) (sum (smallTerm a b) 36)
  ⟨v.lo,v.hi+1⟩

private theorem term_sound (a b : ℤ) (hb : 0 < b) (j : ℕ) :
    Contains (smallTerm a b j) (((a:ℝ)/b)^(2*j+1)/(2*(j:ℝ)+1)) := by
  have ht := ratio_sound (a^(2*j+1)) (b^(2*j+1)*(2*j+1)) (by positivity)
  simpa [smallTerm, div_pow, div_div] using ht

theorem small_sound (a b : ℤ) (ha : 0 ≤ a) (hb : 0 < b) (hab : 3*a ≤ b) :
    Contains (smallLog a b) (Real.log ((1+(a:ℝ)/b)/(1-(a:ℝ)/b))) := by
  let x : ℝ := (a:ℝ)/b
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have h0 : 0 ≤ x := by dsimp [x]; positivity
  have hthird : x ≤ 1/3 := (div_le_iff₀ hb').2 (by
    have h : 3*(a:ℝ) ≤ b := by exact_mod_cast hab
    linarith)
  have h1 : x < 1 := by linarith
  let s : ℝ := ∑ j ∈ range 36, x^(2*j+1)/(2*(j:ℝ)+1)
  let v := mul (integer 2) (sum (smallTerm a b) 36)
  have hv : Contains v (2*s) :=
    mul_sound (by simpa using integer_sound 2)
      (sum_sound (fun j _ => term_sound a b hb j))
  have lx := Real.sum_range_le_log_div h0 h1 36
  have ux := Real.log_div_le_sum_range_add h0 h1 36
  change s ≤ _ at lx
  change _ ≤ s + x^73/(1-x^2) at ux
  have hsquare : x^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ h0 hthird 2
  have hp : x^73 ≤ (1/3:ℝ)^73 := pow_le_pow_left₀ h0 hthird 73
  have hrem : x^73/(1-x^2) ≤ (1/3:ℝ)^73/(8/9) :=
    div_le_div₀ (by positivity) hp (by linarith) (by norm_num at hsquare ⊢; linarith)
  have he : (scale:ℝ)*2*(x^73/(1-x^2)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hrem (by norm_num [scale])).trans (by norm_num [scale])
  change (v.lo:ℝ) ≤ _ ∧ _ ≤ ((v.hi+1:ℤ):ℝ)
  push_cast
  have hS : 0 ≤ (scale:ℝ) := by norm_num [scale]
  exact ⟨hv.1.trans (mul_le_mul_of_nonneg_left (by linarith only [lx]) hS),
    (mul_le_mul_of_nonneg_left (show Real.log ((1+x)/(1-x)) ≤ 2*s+2*(x^73/(1-x^2))
        by linarith only [ux]) hS).trans (by rw [mul_add, ← mul_assoc]; linarith only [hv.2,he])⟩

def logNat (n : ℕ) : Box :=
  let k := n.log2
  let p : ℤ := ((2^k:ℕ):ℤ)
  add (mul (integer k) (smallLog 1 3)) (smallLog ((n:ℤ)-p) ((n:ℤ)+p))

theorem logNat_sound {n : ℕ} (hn : 0 < n) : Contains (logNat n) (Real.log n) := by
  let k := n.log2
  let p : ℕ := 2^k
  have hp : 0 < p := by dsimp [p]; positivity
  have hpn : p ≤ n := (Nat.le_log2 hn.ne').mp le_rfl
  have hnp : n ≤ 2*p := by
    have h := Nat.lt_log2_self (n := n)
    rw [pow_succ, mul_comm] at h
    exact h.le
  have hlo := small_sound ((n:ℤ)-p) ((n:ℤ)+p) (by exact_mod_cast Int.sub_nonneg_of_le (by exact_mod_cast hpn : (p:ℤ) ≤ n))
    (by positivity) (by
      have h : (n:ℤ) ≤ 2*(p:ℤ) := by exact_mod_cast hnp
      linarith)
  have ht : (1+(((n:ℤ)-(p:ℤ):ℤ):ℝ)/(((n:ℤ)+(p:ℤ):ℤ):ℝ)) /
      (1-(((n:ℤ)-(p:ℤ):ℤ):ℝ)/(((n:ℤ)+(p:ℤ):ℤ):ℝ)) = (n:ℝ)/p := by
    push_cast
    have hpd : (0:ℝ) < p := by exact_mod_cast hp
    have hnd : (0:ℝ) < n := by exact_mod_cast hn
    field_simp [hpd.ne', (by positivity : 0 < (n:ℝ)+(p:ℝ)).ne']
    ring
  rw [ht] at hlo
  have htwo : Contains (smallLog 1 3) (Real.log 2) := by
    convert small_sound 1 3 (by decide) (by decide) (by decide) using 2
    norm_num
  have hs := add_sound (mul_sound (integer_sound (k:ℤ)) htwo) hlo
  have he : ((k:ℤ):ℝ)*Real.log 2+Real.log ((n:ℝ)/p) = Real.log n := by
    push_cast
    rw [Real.log_div (by positivity) (by positivity)]
    have hplog : Real.log (p:ℝ) = k*Real.log 2 := by simp [p, Real.log_pow]
    rw [hplog]
    ring
  rw [he] at hs
  simpa only [logNat,k,p] using hs

def logRatio (a b : ℕ) : Box := add (logNat a) (neg (logNat b))

theorem logRatio_sound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Contains (logRatio a b) (Real.log ((a:ℝ)/b)) := by
  rw [Real.log_div (by positivity) (by positivity), sub_eq_add_neg]
  exact add_sound (logNat_sound ha) (neg_sound (logNat_sound hb))

end OMA.StageThreeLogs

#print axioms OMA.StageThreeLogs.small_sound
#print axioms OMA.StageThreeLogs.logRatio_sound
