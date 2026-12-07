import StageThreeFieldData
import PresentationAudit

/-! The checked covers include each monic integral equation in the B = 3 box. -/
noncomputable section
namespace OMA.StageThreeCoverage
open Polynomial NumberField PresentationTests StageThreeFieldKernel StageThreeFieldData
open SiteCircleCriterion LocalRootCriterion
open scoped Polynomial

def model (i : Fin 68) : Equation := representatives[i.val]!

def Covers (p : Equation) : Witness → Prop
  | .root x => 2 ≤ p.degree ∧ p.intEval x = 0
  | .map i u => p.degree = (model i).degree ∧ p.reduceAt (model i) u = ⟨0,0,0⟩

private instance (p : Equation) (w : Witness) : Decidable (Covers p w) := by
  cases w <;> unfold Covers <;> infer_instance

def IsReady (p : Equation) : Prop :=
  p.degree = 1 ∨ (p.constant ≠ 0 ∧ p.constant.natAbs ≤ 3 ∧
    ∀ i : Fin 7, p.intEval (digit i) ≠ 0)

private instance (p : Equation) : Decidable (IsReady p) := by
  unfold IsReady
  infer_instance

private def linearWitness (i : Fin 7) : Witness := linear[i.val]!
private def quadraticWitness (j k : Fin 7) : Witness := quadratic[7*j.val+k.val]!
private def cubicWitness (i j k : Fin 7) : Witness := cubic[49*i.val+7*j.val+k.val]!

private theorem ready : ∀ i : Fin 68, IsReady (model i) := by decide +kernel
private theorem linear_checked : ∀ i : Fin 7,
    Covers (.linear (digit i)) (linearWitness i) := by decide +kernel
private theorem quadratic_checked : ∀ j k : Fin 7,
    Covers (.quadratic (digit j) (digit k)) (quadraticWitness j k) := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
private theorem cubic_checked : ∀ i j k : Fin 7,
    Covers (.cubic (digit i) (digit j) (digit k)) (cubicWitness i j k) := by decide +kernel

theorem model_irreducible (i : Fin 68) : Irreducible ((model i).poly ℚ) := by
  rcases ready i with h | ⟨hc, hb, ht⟩
  · apply irreducible_of_degree_eq_one
    exact (degree_eq_iff_natDegree_eq_of_pos Nat.zero_lt_one).mpr
      (((model i).monicDegree ℚ).natDegree_eq.trans h)
  · exact (model i).irreducible_of_check hc hb ht

private def modelEquiv (p q : Equation) (hp : Irreducible (p.poly ℚ)) (hq : Irreducible (q.poly ℚ))
    (hdeg : p.degree = q.degree) (u : Coords) (hu : p.reduceAt q u = ⟨0,0,0⟩) :
    AdjoinRoot (p.poly ℚ) ≃ₐ[ℚ] AdjoinRoot (q.poly ℚ) := by
  letI : Fact (Irreducible (p.poly ℚ)) := ⟨hp⟩
  letI : Fact (Irreducible (q.poly ℚ)) := ⟨hq⟩
  let t := AdjoinRoot.root (q.poly ℚ)
  let e := AdjoinRoot.liftAlgHom (p.poly ℚ) (Algebra.ofId ℚ _) (u.value t)
    (p.reduceAt_value q u hu)
  have hdim : Module.finrank ℚ (AdjoinRoot (p.poly ℚ)) =
      Module.finrank ℚ (AdjoinRoot (q.poly ℚ)) := by
    calc
      _ = (p.poly ℚ).natDegree := finrank_quotient_span_eq_natDegree
      _ = p.degree := (p.monicDegree ℚ).natDegree_eq
      _ = q.degree := hdeg
      _ = (q.poly ℚ).natDegree := (q.monicDegree ℚ).natDegree_eq.symm
      _ = _ := finrank_quotient_span_eq_natDegree.symm
  exact AlgEquiv.ofBijective e ⟨e.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := e.toLinearMap) hdim).mp
      e.injective⟩

set_option maxRecDepth 5000 in
/-- Every eligible monic equation presents a field isomorphic to a listed model. -/
theorem cover {f : ℤ[X]} (hmem : f ∈ box 3) (hm : f.Monic)
    (hf : Irreducible (ratPoly f)) :
    ∃ i : Fin 68, Nonempty (AdjoinRoot (ratPoly f) ≃ₐ[ℚ] AdjoinRoot ((model i).poly ℚ)) := by
  obtain ⟨hdeg, hc⟩ := PresentationAudit.mem_box_iff.mp hmem
  have use (p : Equation) (w : Witness) (hp : f = p.poly ℤ) (hw : Covers p w) :
      ∃ i : Fin 68, Nonempty (AdjoinRoot (ratPoly f) ≃ₐ[ℚ] AdjoinRoot ((model i).poly ℚ)) := by
    have he : ratPoly f = p.poly ℚ := hp ▸ p.ratPoly
    rw [he] at hf ⊢
    cases w with
    | root x => exact (p.not_irreducible_of_intEval hw.1 hw.2 hf).elim
    | map i u => exact ⟨i, ⟨modelEquiv p (model i) hf (model_irreducible i) hw.1 u hw.2⟩⟩
  have hs : f.natDegree = 0 ∨ f.natDegree = 1 ∨ f.natDegree = 2 ∨ f.natDegree = 3 := by omega
  rcases hs with hn | hn | hn | hn
  · have h1 := hm.natDegree_eq_zero.mp hn
    exact (hf.not_isUnit (by simp [h1, ratPoly])).elim
  · obtain ⟨i, hi⟩ := digit_exists _ (hc 0)
    have hlead : f.coeff 1 = 1 := hn ▸ hm.coeff_natDegree
    refine use (.linear (digit i)) _ ?_ (linear_checked i)
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (show f.natDegree < 2 by omega)]
    simp [Equation.poly, Finset.sum_range_succ, hlead, hi, add_comm]
  · obtain ⟨j, hj⟩ := digit_exists _ (hc 1)
    obtain ⟨k, hk⟩ := digit_exists _ (hc 0)
    have hlead : f.coeff 2 = 1 := hn ▸ hm.coeff_natDegree
    refine use (.quadratic (digit j) (digit k)) _ ?_ (quadratic_checked j k)
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (show f.natDegree < 3 by omega)]
    simp [Equation.poly, Finset.sum_range_succ, hlead, hj, hk]
    ring
  · obtain ⟨i, hi⟩ := digit_exists _ (hc 2)
    obtain ⟨j, hj⟩ := digit_exists _ (hc 1)
    obtain ⟨k, hk⟩ := digit_exists _ (hc 0)
    have hlead : f.coeff 3 = 1 := hn ▸ hm.coeff_natDegree
    refine use (.cubic (digit i) (digit j) (digit k)) _ ?_ (cubic_checked i j k)
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (show f.natDegree < 4 by omega)]
    simp [Equation.poly, Finset.sum_range_succ, hlead, hi, hj, hk]
    ring

theorem stage_of_models (n : ℕ) (h : ∀ i : Fin 68,
    letI : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
    Pass (AdjoinRoot ((model i).poly ℚ)) (3/4) n) : stage 3 n := by
  intro p hmem hm hi
  let : Fact (Irreducible (ratPoly p)) := ⟨hi⟩
  obtain ⟨i, ⟨e⟩⟩ := cover hmem hm hi
  let : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
  have hr : radius 3 = 3/4 := by norm_num [radius]
  change Pass (AdjoinRoot (ratPoly p)) (radius 3) n
  rw [hr]
  exact (pass_congr e (3/4) n).mpr (h i)

end OMA.StageThreeCoverage

#print axioms OMA.StageThreeCoverage.model_irreducible
#print axioms OMA.StageThreeCoverage.cover
#print axioms OMA.StageThreeCoverage.stage_of_models
