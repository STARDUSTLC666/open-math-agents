import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! Exact arithmetic for generator images in presentations of degree at most three. -/
namespace OMA.StageThreeFieldKernel
open Polynomial
open scoped Polynomial

inductive Equation where
  | linear (c : ℤ)
  | quadratic (b c : ℤ)
  | cubic (a b c : ℤ)
  deriving Inhabited

def Equation.degree : Equation → ℕ
  | .linear _ => 1
  | .quadratic .. => 2
  | .cubic .. => 3

def Equation.constant : Equation → ℤ
  | .linear c | .quadratic _ c | .cubic _ _ c => c

def Equation.intEval (p : Equation) (x : ℤ) : ℤ :=
  match p with
  | .linear c => x + c
  | .quadratic b c => (x+b)*x+c
  | .cubic a b c => ((x+a)*x+b)*x+c

noncomputable def Equation.poly (p : Equation) (R : Type*) [CommRing R] : R[X] :=
  match p with
  | .linear c => X + C (c : R)
  | .quadratic b c => X^2 + C (b : R)*X + C (c : R)
  | .cubic a b c => X^3 + C (a : R)*X^2 + C (b : R)*X + C (c : R)

theorem Equation.monicDegree (p : Equation) (R : Type*) [CommRing R] [Nontrivial R] :
    IsMonicOfDegree (p.poly R) p.degree := by
  have hb (b : ℤ) : (C (b : R) * X).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  have ha (a : ℤ) : (C (a : R) * X^2).natDegree ≤ 2 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)
  cases p with
  | linear c =>
    exact (isMonicOfDegree_X R).add_right (by simp)
  | quadratic b c =>
    exact ((isMonicOfDegree_X_pow R 2).add_right ((hb b).trans_lt (by decide))).add_right (by simp)
  | cubic a b c =>
    exact (((isMonicOfDegree_X_pow R 3).add_right ((ha a).trans_lt (by decide))).add_right
      ((hb b).trans_lt (by decide))).add_right (by simp)

theorem Equation.ratPoly (p : Equation) :
    (p.poly ℤ).map (algebraMap ℤ ℚ) = p.poly ℚ := by
  cases p <;> simp [Equation.poly]

theorem Equation.eval_int (p : Equation) (x : ℤ) :
    (p.poly ℤ).eval x = p.intEval x := by
  cases p <;> simp [Equation.poly, Equation.intEval] <;> ring

theorem Equation.coeff_zero (p : Equation) : (p.poly ℤ).coeff 0 = p.constant := by
  cases p <;> simp [Equation.poly, Equation.constant, coeff_zero_eq_eval_zero]

def digit (i : Fin 7) : ℤ := (i.val:ℤ)-3

theorem digit_exists (x : ℤ) (h : x.natAbs ≤ 3) : ∃ i : Fin 7, digit i = x := by
  refine ⟨⟨(x+3).toNat, by omega⟩, ?_⟩
  change ((x+3).toNat:ℤ)-3 = x
  omega

theorem Equation.isRoot_of_intEval (p : Equation) {x : ℤ} (h : p.intEval x = 0) :
    (p.poly ℚ).IsRoot (x : ℚ) := by
  have hzero : (p.poly ℤ).eval x = 0 := (p.eval_int x).trans h
  rw [← p.ratPoly, IsRoot, eval_map]
  have hx : (algebraMap ℤ ℚ) x = (x : ℚ) := by simp
  rw [← hx, eval₂_at_apply, hzero, map_zero]

theorem Equation.not_irreducible_of_intEval (p : Equation) (hdeg : 2 ≤ p.degree)
    {x : ℤ} (hx : p.intEval x = 0) : ¬Irreducible (p.poly ℚ) := by
  intro hp
  have hmono := p.monicDegree ℚ
  have h3 : p.degree ≤ 3 := by cases p <;> simp [Equation.degree]
  have hroots := (hmono.monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (hmono.natDegree_eq ▸ hdeg) (hmono.natDegree_eq ▸ h3)).mp hp
  have hmem := (mem_roots hmono.ne_zero).mpr (p.isRoot_of_intEval hx)
  simp [hroots] at hmem

/-- A rational root of a monic integral equation with nonzero constant divides that constant. -/
theorem Equation.irreducible_of_check (p : Equation)
    (hc : p.constant ≠ 0) (hb : p.constant.natAbs ≤ 3)
    (hcheck : ∀ i : Fin 7, p.intEval (digit i) ≠ 0) : Irreducible (p.poly ℚ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [(p.monicDegree ℚ).natDegree_eq]
    cases p <;> simp [Equation.degree]
  · intro r hr
    have hz : aeval r (p.poly ℤ) = 0 := by
      simpa only [← p.ratPoly, IsRoot, eval_map, ← aeval_def] using hr
    obtain ⟨x, hx, hdvd⟩ := exists_integer_of_is_root_of_monic (p.monicDegree ℤ).monic hz
    rw [p.coeff_zero] at hdvd
    have he : (p.poly ℤ).eval x = 0 := by
      rw [hx, aeval_def, eval₂_at_apply, ← map_zero (algebraMap ℤ ℚ)] at hz
      exact (algebraMap ℤ ℚ).injective_int hz
    obtain ⟨i, rfl⟩ := digit_exists x ((Int.natAbs_le_of_dvd_ne_zero hdvd hc).trans hb)
    exact hcheck i ((p.eval_int _).symm.trans he)

structure Coords where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  deriving DecidableEq, Inhabited

def Coords.addConstant (u : Coords) (c : ℤ) : Coords := ⟨u.c0+c,u.c1,u.c2⟩

def Coords.value {R : Type*} [CommRing R] (u : Coords) (t : R) : R :=
  (u.c0 : R) + (u.c1 : R)*t + (u.c2 : R)*t^2

/-- A multiple of the model equation, extended to degree three for uniform arithmetic. -/
def Equation.cubicRelation : Equation → Coords
  | .linear c => ⟨0,0,c⟩
  | .quadratic b c => ⟨0,c,b⟩
  | .cubic a b c => ⟨c,b,a⟩

/-- Multiply two quadratic expressions and reduce the degree four and three terms. -/
def Coords.mul (r u v : Coords) : Coords :=
  let high := u.c2*v.c2
  let next := u.c1*v.c2 + u.c2*v.c1 - r.c2*high
  ⟨u.c0*v.c0 - r.c0*next,
   u.c0*v.c1 + u.c1*v.c0 - r.c1*next - r.c0*high,
   u.c0*v.c2 + u.c1*v.c1 + u.c2*v.c0 - r.c2*next - r.c1*high⟩

theorem Coords.addConstant_value {R : Type*} [CommRing R] (u : Coords) (c : ℤ) (t : R) :
    (u.addConstant c).value t = u.value t + (c : R) := by
  simp only [Coords.addConstant, Coords.value, Int.cast_add]
  ring

theorem Coords.mul_value {R : Type*} [CommRing R] (r u v : Coords) (t : R)
    (ht : t^3 + r.value t = 0) : (r.mul u v).value t = u.value t * v.value t := by
  have he : u.value t * v.value t - (r.mul u v).value t =
      ((u.c2:R)*(v.c2:R)*t + (u.c1:R)*(v.c2:R) + (u.c2:R)*(v.c1:R)
        - (r.c2:R)*(u.c2:R)*(v.c2:R)) * (t^3 + r.value t) := by
    simp only [Coords.mul, Coords.value, Int.cast_add, Int.cast_sub, Int.cast_mul]
    ring
  rw [ht, mul_zero, sub_eq_zero] at he
  exact he.symm

private def Equation.computeAt (p q : Equation) (u : Coords) : Coords :=
  let r := q.cubicRelation
  match p with
  | .linear c => u.addConstant c
  | .quadratic b c => (r.mul (u.addConstant b) u).addConstant c
  | .cubic a b c => (r.mul ((r.mul (u.addConstant a) u).addConstant b) u).addConstant c

theorem Equation.cubicRelation_root {R : Type*} [CommRing R] [Algebra ℚ R]
    (q : Equation) (t : R) (ht : aeval t (q.poly ℚ) = 0) : t^3 + q.cubicRelation.value t = 0 := by
  cases q <;>
    simp only [Equation.poly, Equation.cubicRelation, Coords.value, map_add, map_mul,
      map_pow, aeval_X, map_intCast, Int.cast_zero, zero_add, zero_mul, add_zero] at ht ⊢
  · linear_combination t^2 * ht
  · linear_combination t * ht
  · linear_combination ht

private def Equation.normalize (q : Equation) (u : Coords) : Coords :=
  match q with
  | .linear c => ⟨u.c0 - c*u.c1 + c^2*u.c2, 0, 0⟩
  | .quadratic b c => ⟨u.c0 - c*u.c2, u.c1 - b*u.c2, 0⟩
  | .cubic .. => u

/-- The final reduction uses the representative's actual degree. -/
def Equation.reduceAt (p q : Equation) (u : Coords) : Coords := q.normalize (p.computeAt q u)

private theorem Equation.normalize_value {R : Type*} [CommRing R] [Algebra ℚ R]
    (q : Equation) (u : Coords) (t : R) (hq : aeval t (q.poly ℚ) = 0) :
    (q.normalize u).value t = u.value t := by
  cases q with
  | linear c =>
    simp only [Equation.normalize, Equation.poly, Coords.value, map_add, aeval_X, map_intCast,
      Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_zero, zero_mul, add_zero] at *
    linear_combination -(u.c1:R)*hq - (u.c2:R)*(t-(c:R))*hq
  | quadratic b c =>
    simp only [Equation.normalize, Equation.poly, Coords.value, map_add, map_mul, map_pow,
      aeval_X, map_intCast, Int.cast_sub, Int.cast_mul, Int.cast_zero, zero_mul, add_zero] at *
    linear_combination -(u.c2:R)*hq
  | cubic a b c => rfl

theorem Equation.reduceAt_sound {R : Type*} [CommRing R] [Algebra ℚ R] (p q : Equation)
    (u : Coords) (hu : p.reduceAt q u = ⟨0,0,0⟩) (t : R) (hq : aeval t (q.poly ℚ) = 0) :
    aeval (u.value t) (p.poly ℚ) = 0 := by
  have hrel := q.cubicRelation_root t hq
  have h := congrArg (fun v : Coords => v.value t) hu
  simp only [Coords.value, Int.cast_zero, zero_mul, add_zero] at h
  change (q.normalize (p.computeAt q u)).value t = 0 at h
  rw [q.normalize_value _ t hq] at h
  have he : (p.computeAt q u).value t = aeval (u.value t) (p.poly ℚ) := by
    cases p <;>
      simp only [Equation.computeAt, Coords.addConstant_value, Coords.mul_value _ _ _ _ hrel,
        Equation.poly, map_add, map_mul, map_pow, aeval_X, map_intCast] <;> ring
  exact he ▸ h

theorem Equation.reduceAt_value (p q : Equation) (u : Coords)
    (hu : p.reduceAt q u = ⟨0,0,0⟩) :
    (aeval (R := ℚ) (u.value (AdjoinRoot.root (q.poly ℚ)))) (p.poly ℚ) = 0 :=
  p.reduceAt_sound q u hu _ (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])

end OMA.StageThreeFieldKernel

#print axioms OMA.StageThreeFieldKernel.Equation.irreducible_of_check
#print axioms OMA.StageThreeFieldKernel.Equation.reduceAt_value
