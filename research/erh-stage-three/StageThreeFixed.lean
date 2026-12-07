import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-! Dyadic real intervals for the finite Taylor computation. -/
namespace OMA.StageThreeFixed
open Finset

def scale : ℤ := 2^96

structure Box where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Inhabited

def Contains (a : Box) (x : ℝ) : Prop :=
  (a.lo:ℝ) ≤ (scale:ℝ)*x ∧ (scale:ℝ)*x ≤ (a.hi:ℝ)

def integer (a : ℤ) : Box := ⟨scale*a, scale*a⟩
def ratio (a b : ℤ) : Box := ⟨scale*a/b,scale*a/b+1⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def lowerProduct (a b : Box) : ℤ :=
  min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
def upperProduct (a b : Box) : ℤ :=
  max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
def mul (a b : Box) : Box := ⟨lowerProduct a b / scale,upperProduct a b / scale + 1⟩

private theorem scale_pos : 0 < scale := by decide
private theorem scale_pos_real : 0 < (scale:ℝ) := by exact_mod_cast scale_pos

private theorem floor_bounds (a b : ℤ) (hb : 0 < b) :
    ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b+1:ℤ):ℝ) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hb').2
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  · apply (div_le_iff₀ hb').2
    have h := Int.ediv_mul_add_emod a b
    have h' := Int.emod_lt_of_pos a hb
    exact_mod_cast (show a ≤ (a/b+1)*b by linarith only [h,h'])

theorem integer_sound (a : ℤ) : Contains (integer a) (a:ℝ) := by simp [Contains, integer]

theorem ratio_sound (a b : ℤ) (hb : 0 < b) : Contains (ratio a b) ((a:ℝ)/b) := by
  simpa only [Contains, ratio, Int.cast_mul, mul_div_assoc] using floor_bounds (scale*a) b hb

theorem add_sound {a b : Box} {x y : ℝ} (ha : Contains a x) (hb : Contains b y) :
    Contains (add a b) (x+y) := by
  simpa only [Contains, add, Int.cast_add, mul_add] using
    And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

theorem neg_sound {a : Box} {x : ℝ} (ha : Contains a x) : Contains (neg a) (-x) := by
  simpa only [Contains, neg, Int.cast_neg, mul_neg] using
    And.intro (neg_le_neg ha.2) (neg_le_neg ha.1)

private theorem slice {l h x : ℝ} (hl : l ≤ x) (hh : x ≤ h) (y : ℝ) :
    min (l*y) (h*y) ≤ x*y ∧ x*y ≤ max (l*y) (h*y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl hy),
      (mul_le_mul_of_nonneg_right hh hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hh hy),
      (mul_le_mul_of_nonpos_right hl hy).trans (le_max_left _ _)⟩

private theorem rectangle {al ah bl bh x y : ℝ} (hal : al ≤ x) (hah : x ≤ ah)
    (hbl : bl ≤ y) (hbh : y ≤ bh) :
    min (min (al*bl) (al*bh)) (min (ah*bl) (ah*bh)) ≤ x*y ∧
      x*y ≤ max (max (al*bl) (al*bh)) (max (ah*bl) (ah*bh)) := by
  have ha := slice hal hah y
  have hl : min (al*bl) (al*bh) ≤ al*y ∧ al*y ≤ max (al*bl) (al*bh) := by
    simpa only [mul_comm al] using slice hbl hbh al
  have hh : min (ah*bl) (ah*bh) ≤ ah*y ∧ ah*y ≤ max (ah*bl) (ah*bh) := by
    simpa only [mul_comm ah] using slice hbl hbh ah
  exact ⟨(min_le_min hl.1 hh.1).trans ha.1, ha.2.trans (max_le_max hl.2 hh.2)⟩

theorem mul_sound {a b : Box} {x y : ℝ} (ha : Contains a x) (hb : Contains b y) :
    Contains (mul a b) (x*y) := by
  have h := rectangle ha.1 ha.2 hb.1 hb.2
  have hl : (lowerProduct a b:ℝ) ≤ (scale:ℝ)*x*((scale:ℝ)*y) := by
    simpa only [lowerProduct, Int.cast_min, Int.cast_mul] using h.1
  have hu : (scale:ℝ)*x*((scale:ℝ)*y) ≤ (upperProduct a b:ℝ) := by
    simpa only [upperProduct, Int.cast_max, Int.cast_mul] using h.2
  have hx : ((scale:ℝ)*x*((scale:ℝ)*y)) / scale = (scale:ℝ)*(x*y) := by
    field_simp [scale_pos_real.ne']
  exact ⟨(floor_bounds (lowerProduct a b) scale scale_pos).1.trans
      ((div_le_div_of_nonneg_right hl scale_pos_real.le).trans_eq hx),
    hx.symm.trans_le ((div_le_div_of_nonneg_right hu scale_pos_real.le).trans
      (floor_bounds (upperProduct a b) scale scale_pos).2)⟩

def pow (a : Box) : ℕ → Box
  | 0 => integer 1
  | n+1 => mul (pow a n) a

theorem pow_sound {a : Box} {x : ℝ} (ha : Contains a x) (n : ℕ) : Contains (pow a n) (x^n) := by
  induction n with
  | zero => simpa [pow] using integer_sound 1
  | succ n ih => simpa [pow, pow_succ] using mul_sound ih ha

def sum (f : ℕ → Box) : ℕ → Box
  | 0 => integer 0
  | n+1 => add (sum f n) (f n)

theorem sum_sound {f : ℕ → Box} {a : ℕ → ℝ} {n : ℕ} (h : ∀ j < n, Contains (f j) (a j)) :
    Contains (sum f n) (∑ j ∈ range n, a j) := by
  induction n with
  | zero => simpa [sum] using integer_sound 0
  | succ n ih =>
    rw [sum, sum_range_succ]
    exact add_sound (ih (fun j hj => h j (by omega))) (h n (Nat.lt_succ_self n))

end OMA.StageThreeFixed

#print axioms OMA.StageThreeFixed.ratio_sound
#print axioms OMA.StageThreeFixed.mul_sound
#print axioms OMA.StageThreeFixed.sum_sound
