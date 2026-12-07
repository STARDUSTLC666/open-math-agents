import StageThreeExtraQuadraticOrders
import StageTwoIdealCount
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! The Dirichlet characters of the four new quadratic discriminants. -/
noncomputable section
namespace OMA.StageThreeExtraQuadraticSymbols

open StageThreeExtraQuadraticOrders StageTwoIdealCount StageTwoQuadraticFactor NumberField ZMod
open scoped NumberField

def modulus : Family → ℕ
  | .neg11 => 11
  | .pos13 => 13
  | .pos17 => 17
  | .pos21 => 21

instance (d : Family) : NeZero (modulus d) := ⟨by cases d <;> decide⟩

def values : Family → List ℤ
  | .neg11 => [0,1,-1,1,1,1,-1,-1,-1,1,-1]
  | .pos13 => [0,1,-1,1,1,-1,-1,-1,-1,1,1,-1,1]
  | .pos17 => [0,1,1,-1,1,-1,-1,-1,1,1,-1,-1,-1,1,-1,1,1]
  | .pos21 => [0,1,-1,0,1,1,0,0,-1,0,-1,-1,0,-1,0,0,1,1,0,-1,1]

def val (d : Family) (r : ZMod (modulus d)) : ℤ := (values d)[r.val]?.getD 0

private theorem one (d : Family) : val d 1 = 1 := by cases d <;> decide +kernel
private theorem mul (d : Family) : ∀ a b, val d (a*b) = val d a * val d b := by
  cases d <;> decide +kernel
private theorem nonunit (d : Family) : ∀ r : ZMod (modulus d), ¬r.val.Coprime (modulus d) → val d r = 0 := by
  cases d <;> decide +kernel
theorem values_three (d : Family) : ∀ r, val d r = 0 ∨ val d r = 1 ∨ val d r = -1 := by
  cases d <;> decide +kernel

def char (d : Family) : DirichletCharacter ℂ (modulus d) where
  toFun r := (val d r : ℂ)
  map_one' := by rw [one]; norm_num
  map_mul' a b := by rw [mul,Int.cast_mul]
  map_nonunit' r hr := by
    have h : ¬r.val.Coprime (modulus d) := fun hc => hr (by simpa only [ZMod.natCast_zmod_val] using
      ((ZMod.isUnit_iff_coprime r.val (modulus d)).mpr hc))
    simp only [nonunit d r h,Int.cast_zero]

/-- A split prime has `e+1` choices, an inert prime only even exponents,
and a ramified prime has one choice at every exponent. -/
def expected (d : Family) (p e : ℕ) : ℕ :=
  if val d (p:ZMod (modulus d)) = 0 then 1 else
  if val d (p:ZMod (modulus d)) = 1 then e+1 else if Even e then 1 else 0

theorem prime_sum (d : Family) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (∑ i ∈ (p^e).divisors, char d i) = (expected d p e : ℂ) := by
  rw [Nat.sum_divisors_prime_pow hp]; simp only [Nat.cast_pow,map_pow]
  change ∑ i ∈ Finset.range (e+1), ((val d (p:ZMod (modulus d)) : ℤ):ℂ)^i = _
  rcases values_three d (p:ZMod (modulus d)) with h | h | h
  · simp [expected,h,Finset.sum_range_succ']
  · simp [expected,h]
  · simp [expected,h,neg_one_geom_sum,Nat.even_add_one]; split <;> simp_all

/-- These are arithmetic hypotheses for the actual quadratic field, not computational input bins. -/
theorem counts_of_local {K : Type} [Field K] [NumberField K] (d : Family)
    (h : ∀ p e : ℕ, p.Prime → Nat.card (Fiber K (p^e)) = expected d p e) : Counts K (char d) :=
  counts_of_prime_powers _ (fun p e hp => by rw [prime_sum d hp e,h p e hp])


local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem tab11 : ∀ r : ZMod 11, val .neg11 r = quadraticChar (ZMod 11) r := by
  intro r
  fin_cases r <;> decide +kernel

private theorem tab13 : ∀ r : ZMod 13, val .pos13 r = quadraticChar (ZMod 13) r := by
  intro r
  fin_cases r <;> decide +kernel

private theorem tab17 : ∀ r : ZMod 17, val .pos17 r = quadraticChar (ZMod 17) r := by
  intro r
  fin_cases r <;> decide +kernel

private theorem tab21 : ∀ r : ZMod 21, val .pos21 r =
    quadraticChar (ZMod 3) (ZMod.castHom (by decide : 3 ∣ 21) (ZMod 3) r) *
    quadraticChar (ZMod 7) (ZMod.castHom (by decide : 7 ∣ 21) (ZMod 7) r) := by
  intro r
  fin_cases r <;> decide +kernel

private theorem sym_nat (q : ℕ) [Fact q.Prime] (n : ℕ) :
    legendreSym q n = quadraticChar (ZMod q) (n : ZMod q) := by
  unfold legendreSym
  rw [Int.cast_natCast]

private theorem neg_prime {p q : ℕ} [hp : Fact p.Prime] [Fact q.Prime]
    (h2 : p ≠ 2) (hq : q%4 = 3) : legendreSym p (-(q:ℤ)) = legendreSym q p := by
  rw [legendreSym.at_neg h2]
  have ho := hp.out.eq_two_or_odd.resolve_left h2
  rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with h | h
  · have hr := (legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := q) h (by omega)).symm
    simp [χ₄_nat_one_mod_four h, hr]
  · have hr := legendreSym.quadratic_reciprocity_three_mod_four hq h
    simp [χ₄_nat_three_mod_four h, hr]

set_option backward.isDefEq.respectTransparency false in
theorem symbol {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (d : Family) :
    legendreSym p (disc d) = val d (p : ZMod (modulus d)) := by
  cases d with
  | neg11 =>
    change legendreSym p (-11) = val .neg11 _
    rw [show (-11:ℤ) = -((11:ℕ):ℤ) by decide, neg_prime h2 (by decide), sym_nat]
    exact (tab11 p).symm
  | pos13 =>
    change legendreSym p 13 = val .pos13 _
    have hr := legendreSym.quadratic_reciprocity_one_mod_four (p := 13) (q := p) (by decide) h2
    norm_num only [Nat.cast_ofNat] at hr
    rw [hr, sym_nat]
    exact (tab13 p).symm
  | pos17 =>
    change legendreSym p 17 = val .pos17 _
    have hr := legendreSym.quadratic_reciprocity_one_mod_four (p := 17) (q := p) (by decide) h2
    norm_num only [Nat.cast_ofNat] at hr
    rw [hr, sym_nat]
    exact (tab17 p).symm
  | pos21 =>
    change legendreSym p 21 = val .pos21 _
    rw [show (21:ℤ) = (-((3:ℕ):ℤ))*(-((7:ℕ):ℤ)) by decide, legendreSym.mul,
      neg_prime h2 (q := 3) (by decide), neg_prime h2 (q := 7) (by decide), sym_nat, sym_nat]
    simpa only [map_natCast] using (tab21 p).symm

end OMA.StageThreeExtraQuadraticSymbols

#print axioms OMA.StageThreeExtraQuadraticSymbols.char
#print axioms OMA.StageThreeExtraQuadraticSymbols.counts_of_local
#print axioms OMA.StageThreeExtraQuadraticSymbols.symbol
