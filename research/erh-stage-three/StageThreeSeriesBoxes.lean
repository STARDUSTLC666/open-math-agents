import StageThreeFixed
import Mathlib.RingTheory.PowerSeries.Basic

/-! Sound coefficientwise interval arithmetic for real coefficients of complex power series. -/
namespace OMA.StageThreeSeriesBoxes
open Finset StageThreeFixed
open scoped PowerSeries

def Encloses (b : Box) (z : ℂ) : Prop :=
  ∃ x : ℝ, z = (x:ℂ) ∧ Contains b x

theorem sound_real {b : Box} {x : ℝ} (h : Contains b x) : Encloses b (x:ℂ) := ⟨x,rfl,h⟩

theorem enc_add {a b : Box} {x y : ℂ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (add a b) (x+y) := by
  obtain ⟨u,rfl,hu⟩ := ha
  obtain ⟨v,rfl,hv⟩ := hb
  exact ⟨u+v, by simp, add_sound hu hv⟩

theorem enc_neg {a : Box} {x : ℂ} (h : Encloses a x) : Encloses (neg a) (-x) := by
  obtain ⟨u,rfl,hu⟩ := h
  exact ⟨-u, by simp, neg_sound hu⟩

theorem enc_mul {a b : Box} {x y : ℂ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (mul a b) (x*y) := by
  obtain ⟨u,rfl,hu⟩ := ha
  obtain ⟨v,rfl,hv⟩ := hb
  exact ⟨u*v, by simp, mul_sound hu hv⟩

theorem enc_integer (k : ℤ) : Encloses (integer k) (k:ℂ) := by
  simpa using sound_real (integer_sound k)

theorem enc_ratio (a b : ℤ) (h : 0 < b) : Encloses (ratio a b) ((a:ℂ)/b) := by
  simpa using sound_real (ratio_sound a b h)

theorem enc_sum {a : ℕ → Box} {p : ℕ → ℂ} {n : ℕ} (h : ∀ i < n, Encloses (a i) (p i)) :
    Encloses (sum a n) (∑ i ∈ range n, p i) := by
  induction n with
  | zero => simpa [sum] using enc_integer 0
  | succ n ih =>
    rw [sum, sum_range_succ]
    exact enc_add (ih (fun i hi => h i (by omega))) (h n (Nat.lt_succ_self _))

abbrev BSeries := ℕ → Box

def Sound (a : BSeries) (p : ℂ⟦X⟧) : Prop := ∀ j, Encloses (a j) (PowerSeries.coeff j p)

def constant (a : Box) : BSeries := fun j => if j = 0 then a else integer 0
def one : BSeries := constant (integer 1)
def X : BSeries := fun j => if j = 1 then integer 1 else integer 0
def plus (a b : BSeries) : BSeries := fun j => add (a j) (b j)
def minus (a b : BSeries) : BSeries := fun j => add (a j) (neg (b j))
def times (a b : BSeries) : BSeries := fun j =>
  sum (fun i => mul (a i) (b (j-i))) (j+1)
def scaleBy (a : Box) (b : BSeries) : BSeries := fun j => mul a (b j)
def power (a : BSeries) : ℕ → BSeries
  | 0 => one
  | n+1 => times (power a n) a
def sums (a : ℕ → BSeries) (n : ℕ) : BSeries := fun j => sum (fun i => a i j) n

theorem constant_sound {a : Box} {z : ℂ} (h : Encloses a z) :
    Sound (constant a) (PowerSeries.C z) := by
  intro j
  cases j with
  | zero => simpa [constant] using h
  | succ j => simpa [constant, PowerSeries.coeff_C] using enc_integer 0

theorem one_sound : Sound one 1 := by simpa [one] using constant_sound (enc_integer 1)

theorem X_sound : Sound X PowerSeries.X := by
  intro j
  rw [PowerSeries.coeff_X]
  by_cases hj : j = 1
  · simpa [X,hj] using enc_integer 1
  · simpa [X,hj] using enc_integer 0

theorem plus_sound {a b : BSeries} {p q : ℂ⟦X⟧} (ha : Sound a p) (hb : Sound b q) :
    Sound (plus a b) (p+q) := by
  intro j
  rw [map_add]
  exact enc_add (ha j) (hb j)

theorem minus_sound {a b : BSeries} {p q : ℂ⟦X⟧} (ha : Sound a p) (hb : Sound b q) :
    Sound (minus a b) (p-q) := by
  intro j
  rw [map_sub,sub_eq_add_neg]
  exact enc_add (ha j) (enc_neg (hb j))

theorem times_sound {a b : BSeries} {p q : ℂ⟦X⟧} (ha : Sound a p) (hb : Sound b q) :
    Sound (times a b) (p*q) := by
  intro j
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun i => PowerSeries.coeff i.1 p * PowerSeries.coeff i.2 q)]
  exact enc_sum (fun i _ => enc_mul (ha i) (hb (j-i)))

theorem scaleBy_sound {a : Box} {z : ℂ} {b : BSeries} {p : ℂ⟦X⟧}
    (ha : Encloses a z) (hb : Sound b p) : Sound (scaleBy a b) (PowerSeries.C z*p) := by
  intro j
  rw [PowerSeries.coeff_C_mul]
  exact enc_mul ha (hb j)

theorem power_sound {a : BSeries} {p : ℂ⟦X⟧} (ha : Sound a p) (n : ℕ) :
    Sound (power a n) (p^n) := by
  induction n with
  | zero => exact one_sound
  | succ n ih => rw [pow_succ]; exact times_sound ih ha

theorem sums_sound {a : ℕ → BSeries} {p : ℕ → ℂ⟦X⟧} {n : ℕ} (h : ∀ i < n, Sound (a i) (p i)) :
    Sound (sums a n) (∑ i ∈ range n, p i) := by
  intro j
  rw [map_sum]
  exact enc_sum (fun i hi => h i hi j)

end OMA.StageThreeSeriesBoxes

#print axioms OMA.StageThreeSeriesBoxes.times_sound
#print axioms OMA.StageThreeSeriesBoxes.sums_sound
