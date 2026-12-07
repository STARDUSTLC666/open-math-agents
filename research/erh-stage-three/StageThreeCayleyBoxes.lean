import StageThreeSeriesBoxes
import StageThreeCayleyJet
import Mathlib.Algebra.Polynomial.Coeff

/-! The finite rational coefficient operations for a centered Cayley substitution. -/
noncomputable section
namespace OMA.StageThreeCayleyBoxes
open Finset StageThreeSeriesBoxes StageThreeCayleyJet
open StageThreeFixed (Box integer ratio mul)
open scoped PowerSeries

local notation "PS" => ℂ⟦X⟧

def GPower (j k : ℕ) : ℤ :=
  if k = 0 then (if j = 0 then 1 else 0)
  else if k ≤ j then (3:ℤ)^k * ((j-1).choose (k-1):ℤ) else 0

private theorem GPower_eq (j k : ℕ) : (GPower j k : ℂ) = PowerSeries.coeff j (G^k) := by
  rw [coeff_G_pow, GPower]
  split_ifs <;> push_cast <;> rfl

def substitute (a : BSeries) : BSeries := fun j =>
  StageThreeFixed.sum (fun k => mul (a k) (integer (GPower j k))) (j+1)

theorem substitute_sound {a : BSeries} {p : PS} (h : Sound a p) :
    Sound (substitute a) (p.subst G) := by
  intro j
  rw [StageThreeCayleyJet.coeff_subst]
  exact enc_sum (fun k _ => enc_mul (h k) ((GPower_eq _ _) ▸ enc_integer _))

def oneMinus (d : ℕ) : BSeries := fun j => integer ((-1)^j * (d.choose j:ℤ))

theorem oneMinus_sound (d : ℕ) : Sound (oneMinus d) ((1-(PowerSeries.X:PS))^d) := by
  intro j
  have h : (1-(PowerSeries.X:PS))^d = PowerSeries.rescale (-1:ℂ) ((1+PowerSeries.X)^d) := by
    rw [map_pow, map_add, map_one, PowerSeries.rescale_neg_one_X, sub_eq_add_neg]
  have hcoe : (1+(PowerSeries.X:PS))^d =
      ((((1:Polynomial ℂ)+Polynomial.X)^d : Polynomial ℂ):PS) := by simp
  rw [h, PowerSeries.coeff_rescale, hcoe, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  simpa [oneMinus, mul_comm] using enc_integer ((-1)^j * (d.choose j:ℤ))

def onePlusCayley : BSeries := fun j => integer (if j = 0 then 1 else 3)

theorem onePlusCayley_sound : Sound onePlusCayley (1+G) := by
  intro j
  rw [map_add, ← pow_one G, coeff_G_pow]
  cases j with
  | zero => simpa [onePlusCayley, PowerSeries.coeff_one] using enc_integer 1
  | succ j => simpa [onePlusCayley, PowerSeries.coeff_one] using enc_integer 3

def fromCenter (d : ℕ) (a : BSeries) : BSeries :=
  times (times (oneMinus d) onePlusCayley) (substitute a)

theorem fromCenter_sound (d : ℕ) {a : BSeries} {p : PS} (ha : Sound a p) :
    Sound (fromCenter d a) ((1-PowerSeries.X)^d * (1+G) * p.subst G) :=
  times_sound (times_sound (oneMinus_sound d) onePlusCayley_sound) (substitute_sound ha)

end OMA.StageThreeCayleyBoxes

#print axioms OMA.StageThreeCayleyBoxes.substitute_sound
#print axioms OMA.StageThreeCayleyBoxes.fromCenter_sound
