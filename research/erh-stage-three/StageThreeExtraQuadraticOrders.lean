import StageThreeCoverage
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind

/-! Integral bases for the four quadratic fields newly appearing at stage three. -/
noncomputable section
namespace OMA.StageThreeExtraQuadraticOrders
open Polynomial NumberField StageThreeCoverage StageThreeFieldKernel
open scoped NumberField Polynomial

inductive Family | neg11 | pos13 | pos17 | pos21 deriving DecidableEq

def index : Family → Fin 68
  | .neg11 => 1
  | .pos13 => 9
  | .pos17 => 10
  | .pos21 => 11

def a : Family → ℤ
  | .neg11 => -3
  | .pos13 | .pos21 => 3
  | .pos17 => 2

def b : Family → ℤ
  | .neg11 | .pos13 => 1
  | .pos17 | .pos21 => 3

def disc (d : Family) : ℤ := 4*a d + b d^2

abbrev rep (d : Family) : ℚ[X] := (model (index d)).poly ℚ

private theorem equation (d : Family) : model (index d) = .quadratic (-b d) (-a d) := by
  cases d <;> rfl

def poly (d : Family) (R : Type*) [CommRing R] : R[X] :=
  X^2 - (C (b d : R)*X + C (a d : R))
theorem poly_monic (d : Family) (R : Type*) [CommRing R] [Nontrivial R] : (poly d R).Monic := by
  unfold poly; monicity <;> decide
theorem poly_degree (d : Family) (R : Type*) [CommRing R] [Nontrivial R] : (poly d R).natDegree = 2 := by
  unfold poly; compute_degree!

theorem rep_eq (d : Family) : rep d = poly d ℚ := by
  rw [rep, equation]
  simp only [Equation.poly, poly, Int.cast_neg, map_neg, neg_mul]
  ring

theorem poly_map (d : Family) (R : Type*) [CommRing R] :
    (poly d ℤ).map (Int.castRingHom R) = poly d R := by simp [poly]


instance (d : Family) : Fact (Irreducible (rep d)) := ⟨model_irreducible (index d)⟩

abbrev K (d : Family) := AdjoinRoot (rep d)
abbrev QA (d : Family) := QuadraticAlgebra ℚ (a d : ℚ) (b d : ℚ)
private def embedding (d : Family) : K d →ₐ[ℚ] QA d :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ..) QuadraticAlgebra.omega (by
    rw [rep_eq]; simp only [poly, eval₂_sub, eval₂_X, eval₂_add, eval₂_mul, eval₂_C,
      sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]; simp [add_comm])
private theorem embedding_root (d : Family) :
    embedding d (AdjoinRoot.root (rep d)) = QuadraticAlgebra.omega :=
  AdjoinRoot.liftAlgHom_root ..

private theorem root_integral (d : Family) : IsIntegral ℤ (AdjoinRoot.root (rep d)) := by
  refine ⟨poly d ℤ, poly_monic .., ?_⟩
  have h : (poly d ℤ).map (algebraMap ℤ ℚ) = rep d := (poly_map d ℚ).trans (rep_eq d).symm
  change aeval (AdjoinRoot.root (rep d)) (poly d ℤ) = 0
  rw [← aeval_map_algebraMap ℚ, h]
  exact (AdjoinRoot.aeval_eq (rep d)).trans AdjoinRoot.mk_self

def theta (d : Family) : 𝓞 (K d) := ⟨_,root_integral d⟩
theorem theta_minpoly (d : Family) : minpoly ℤ (theta d) = poly d ℤ := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ (K d) (theta d).isIntegral]
  change minpoly ℚ (AdjoinRoot.root (rep d)) = _
  have hm : (rep d).Monic := rep_eq d ▸ poly_monic d ℚ
  exact (AdjoinRoot.minpoly_powerBasis_gen_of_monic hm).trans ((rep_eq d).trans (poly_map d ℚ).symm)

/-- A trace pair modulo the discriminant detects all possible denominators in this basis. -/
private def Table (d : Family) : Prop := ∀ t u : ZMod (disc d).natAbs,
  (a d : ZMod _) * t^2 + (b d : ZMod _)*t*u - u^2 = 0 →
    (2*(a d : ZMod _) + (b d : ZMod _)^2)*t - (b d : ZMod _)*u = 0 ∧ 2*u - (b d : ZMod _)*t = 0

private theorem table (d : Family) : Table d := by
  cases d <;> unfold Table
  · rw [show (disc .neg11).natAbs = 11 by decide]; decide +kernel
  · rw [show (disc .pos13).natAbs = 13 by decide]; decide +kernel
  · rw [show (disc .pos17).natAbs = 17 by decide]; decide +kernel
  · rw [show (disc .pos21).natAbs = 21 by decide]; decide +kernel

private theorem trace_norm_int (d : Family) {z : QA d} (hz : IsIntegral ℤ z) :
    (∃ t : ℤ, (t:ℚ) = QuadraticAlgebra.trace z) ∧ (∃ n : ℤ, (n:ℚ) = z.norm) := by
  have hs : IsIntegral ℤ (star z) := map_isIntegral_int (starRingEnd (QA d)) hz
  constructor
  · apply IsIntegrallyClosed.isIntegral_iff.mp
    apply (isIntegral_algebraMap_iff (QuadraticAlgebra.algebraMap_injective (a := (a d:ℚ)) (b := (b d:ℚ)))).mp
    rw [QuadraticAlgebra.algebraMap_trace_eq_add_star]; exact hz.add hs
  · apply IsIntegrallyClosed.isIntegral_iff.mp
    apply (isIntegral_algebraMap_iff (QuadraticAlgebra.algebraMap_injective (a := (a d:ℚ)) (b := (b d:ℚ)))).mp
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]; exact hz.mul hs

private theorem coords (d : Family) {z : QA d} (hz : IsIntegral ℤ z) :
    ∃ i j : ℤ, (i:ℚ) = z.re ∧ (j:ℚ) = z.im := by
  obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := trace_norm_int d hz
  have hw : IsIntegral ℤ (QuadraticAlgebra.omega : QA d) :=
    embedding_root d ▸ map_isIntegral_int (embedding d) (root_integral d)
  obtain ⟨u, hu⟩ := (trace_norm_int d (hw.mul hz)).1
  simp only [QuadraticAlgebra.trace_def,QuadraticAlgebra.norm_def,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul,QuadraticAlgebra.omega_re,QuadraticAlgebra.omega_im,zero_mul,
    one_mul,zero_add,mul_one] at ht hu hn
  have he : a d*t^2 + b d*t*u - u^2 = disc d*n := by
    exact_mod_cast (show (a d:ℚ)*(t:ℚ)^2 + (b d:ℚ)*t*u-(u:ℚ)^2 = (disc d:ℚ)*n by
      rw [ht,hu,hn]; push_cast [disc]; ring)
  let M := (disc d).natAbs
  have hm : ((disc d : ℤ) : ZMod M) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.natAbs_dvd.mpr (dvd_refl _))
  have hc := congrArg (fun k : ℤ => (k : ZMod M)) he
  push_cast at hc; rw [hm,zero_mul] at hc
  obtain ⟨h₁,h₂⟩ := table d t u hc
  have dvd_of_zero (v : ℤ) (h : (v : ZMod M) = 0) : disc d ∣ v :=
    Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
  obtain ⟨i, hi⟩ := dvd_of_zero ((2*a d + b d^2)*t-b d*u) (by push_cast; exact h₁)
  obtain ⟨j, hj⟩ := dvd_of_zero (2*u-b d*t) (by push_cast; exact h₂)
  have hd : (disc d:ℚ) ≠ 0 := by exact_mod_cast (show disc d ≠ 0 by cases d <;> decide)
  refine ⟨i,j, mul_left_cancel₀ hd ?_, mul_left_cancel₀ hd ?_⟩
  · have := congrArg (fun k : ℤ => (k:ℚ)) hi
    push_cast at this; rw [← this,ht,hu]; push_cast [disc]; ring
  · have := congrArg (fun k : ℤ => (k:ℚ)) hj
    push_cast at this; rw [← this,ht,hu]; push_cast [disc]; ring

set_option backward.isDefEq.respectTransparency false in
theorem integral_basis (d : Family) (z : 𝓞 (K d)) : ∃ i j : ℤ, z = i + j*theta d := by
  obtain ⟨i,j,hi,hj⟩ := coords d (z := embedding d (z : K d)) (map_isIntegral_int (embedding d) z.property)
  refine ⟨i,j,?_⟩; apply RingOfIntegers.ext; apply (embedding d).injective
  change embedding d z.val = embedding d ((i:K d)+(j:K d)*AdjoinRoot.root (rep d))
  rw [map_add,map_mul,map_intCast,map_intCast,embedding_root]
  apply QuadraticAlgebra.ext
  · simpa using hi.symm
  · simpa using hj.symm

theorem exponent_one (d : Family) : RingOfIntegers.exponent (theta d) = 1 := by
  apply RingOfIntegers.exponent_eq_one_iff.mpr; apply Algebra.eq_top_iff.mpr
  intro z; obtain ⟨i,j,rfl⟩ := integral_basis d z
  exact Subalgebra.add_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.mul_mem _
    (Subalgebra.intCast_mem _ _) (Algebra.self_mem_adjoin_singleton ℤ _))


end OMA.StageThreeExtraQuadraticOrders

#print axioms OMA.StageThreeExtraQuadraticOrders.theta_minpoly
#print axioms OMA.StageThreeExtraQuadraticOrders.integral_basis
#print axioms OMA.StageThreeExtraQuadraticOrders.exponent_one
