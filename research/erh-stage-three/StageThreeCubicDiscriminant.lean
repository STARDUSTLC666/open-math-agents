import StageThreeCoverage
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! The integral generators in the degree-three part of the checked census
give the uniform discriminant bound needed by the contour estimate. -/
noncomputable section
namespace OMA.StageThreeCubicDiscriminant

open Polynomial NumberField StageThreeCoverage StageThreeFieldKernel Module
open scoped NumberField

private theorem power_basis_dvd (K : Type) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (hint : IsIntegral ℤ pb.gen)
    (d : ℤ) (hd : Algebra.discr ℚ pb.basis = (d : ℚ)) : discr K ∣ d := by
  classical
  let e := (integralBasis K).indexEquiv pb.basis
  let b := (integralBasis K).reindex e
  let v (i : Fin pb.dim) : 𝓞 K := ⟨pb.gen ^ i.val, hint.pow i.val⟩
  let P : Matrix (Fin pb.dim) (Fin pb.dim) ℤ :=
    fun i j => (RingOfIntegers.basis K).repr (v j) (e.symm i)
  have he : b.toMatrix pb.basis = P.map (algebraMap ℤ ℚ) := by
    ext i j
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply]
    rw [show pb.basis j = algebraMap (𝓞 K) K (v j) from pb.basis_eq_pow j,
      integralBasis_repr_apply]
    rfl
  have h := Algebra.discr_of_matrix_vecMul b (b.toMatrix pb.basis)
  have hdet : (P.map (algebraMap ℤ ℚ)).det = (P.det : ℚ) :=
    ((algebraMap ℤ ℚ).map_det P).symm
  have hb : Algebra.discr ℚ b = (discr K : ℚ) := by
    dsimp only [b]
    rw [Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
  rw [Basis.toMatrix_map_vecMul, he, hdet, hb, hd] at h
  refine ⟨P.det ^ 2, ?_⟩
  exact_mod_cast (h.trans (mul_comm _ _))

private theorem norm_aeval_eq_resultant (K : Type) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (g : ℚ[X]) (n : ℕ) (hn : g.natDegree ≤ n) :
    Algebra.norm ℚ (aeval pb.gen g) =
      (minpoly ℚ pb.gen).resultant g (minpoly ℚ pb.gen).natDegree n := by
  classical
  let E := AlgebraicClosure K
  let F := minpoly ℚ pb.gen
  let φ := algebraMap ℚ E
  have hm : F.Monic := minpoly.monic pb.isIntegral_gen
  apply FaithfulSMul.algebraMap_injective ℚ E
  rw [Algebra.norm_eq_prod_embeddings, ← Polynomial.resultant_map_map,
    ← natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℚ E),
    Polynomial.resultant_eq_prod_eval _ _ _ (natDegree_map_le.trans hn) (IsAlgClosed.splits _),
    (hm.map φ).leadingCoeff, one_pow, one_mul]
  have hsep : F.Separable := Algebra.IsSeparable.isSeparable ℚ pb.gen
  have hnodup : (F.aroots E).Nodup := nodup_roots (Polynomial.Separable.map hsep)
  calc
    _ = ∏ x : {x // x ∈ F.aroots E}, (g.map φ).eval (x : E) := by
      apply Fintype.prod_equiv pb.liftEquiv'
      intro σ
      simpa only [φ, eval_map_algebraMap, PowerBasis.liftEquiv'_apply_coe] using
        (aeval_algHom_apply σ pb.gen g).symm
    _ = _ := by
      rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod,
        Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
      intro x
      rfl

theorem power_basis_cubic_discr (K : Type) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) {f : ℚ[X]} (hf : minpoly ℚ pb.gen = f)
    (hd : f.natDegree = 3) (hm : f.Monic) :
    Algebra.discr ℚ pb.basis = f.discr := by
  have hdeg : Module.finrank ℚ K = 3 := by
    rw [pb.finrank, ← pb.natDegree_minpoly, hf, hd]
  rw [Algebra.discr_powerBasis_eq_norm, hf, hdeg,
    norm_aeval_eq_resultant K pb _ (f.natDegree-1) (natDegree_derivative_le f), hf]
  have h := Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp (by omega : 0 < f.natDegree))
  rw [h, hm.leadingCoeff, hd]
  norm_num

theorem cubic_formula {R : Type} [CommRing R] [Nontrivial R] (a b c : ℤ) :
    ((Equation.cubic a b c).poly R).discr =
      ((a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c : ℤ) : R) := by
  have hm := (Equation.cubic a b c).monicDegree R
  rw [Polynomial.discr_of_degree_eq_three
    ((degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 3)).2 hm.natDegree_eq)]
  simp only [Equation.poly, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  norm_num

def discValue : Equation → ℤ
  | .cubic a b c => a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c
  | _ => 0

private theorem checked (i : Fin 56) :
    let j : Fin 68 := ⟨i.val+12, by omega⟩
    (model j).degree = 3 ∧ 0 < (discValue (model j)).natAbs ∧
      (discValue (model j)).natAbs ≤ 823 := by
  revert i
  decide +kernel

/-- Every cubic representative has degree three as a field over the rationals. -/
theorem model_degree (i : Fin 68) (hi : 12 ≤ i.val) :
    Module.finrank ℚ (AdjoinRoot ((model i).poly ℚ)) = 3 := by
  let j : Fin 56 := ⟨i.val-12, by omega⟩
  have hj : (⟨j.val+12, by omega⟩ : Fin 68) = i := Fin.ext (by dsimp [j]; omega)
  have h := (checked j).1
  rw [hj] at h
  exact finrank_quotient_span_eq_natDegree.trans (((model i).monicDegree ℚ).natDegree_eq.trans h)

/-- The discriminant of the displayed rational power basis is the explicit
integer used by the external contour calculation. This does not yet assert
that this basis is an integral basis. -/
theorem model_power_basis_discr (i : Fin 68) (hi : 12 ≤ i.val) :
    letI : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
    let pb := AdjoinRoot.powerBasis ((model i).monicDegree ℚ).ne_zero
    Algebra.discr ℚ pb.basis = (discValue (model i) : ℚ) := by
  let : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
  dsimp only
  have hd : (model i).degree = 3 := by
    rw [← ((model i).monicDegree ℚ).natDegree_eq, ← finrank_quotient_span_eq_natDegree]
    exact model_degree i hi
  rw [power_basis_cubic_discr _ _
    (AdjoinRoot.minpoly_powerBasis_gen_of_monic ((model i).monicDegree ℚ).monic)
    (((model i).monicDegree ℚ).natDegree_eq.trans hd) ((model i).monicDegree ℚ).monic]
  generalize hp : model i = p at hd ⊢
  cases p with
  | linear c => simp [Equation.degree] at hd
  | quadratic b c => simp [Equation.degree] at hd
  | cubic a b c => exact cubic_formula a b c

/-- The absolute field discriminant divides the polynomial discriminant and
is at most 823 in every cubic representative. -/
theorem model_discr_le (i : Fin 68) (hi : 12 ≤ i.val) :
    letI : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
    (discr (AdjoinRoot ((model i).poly ℚ))).natAbs ≤ 823 := by
  let : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
  let j : Fin 56 := ⟨i.val-12, by omega⟩
  have hj : (⟨j.val+12, by omega⟩ : Fin 68) = i := Fin.ext (by dsimp [j]; omega)
  have hh := checked j
  dsimp only at hh
  rw [hj] at hh
  have hpoly : ((model i).poly ℚ).discr = (discValue (model i) : ℚ) := by
    generalize hp : model i = p at hh ⊢
    cases p with
    | linear c => simp [Equation.degree] at hh
    | quadratic b c => simp [Equation.degree] at hh
    | cubic a b c => exact cubic_formula a b c
  let f := (model i).poly ℚ
  let K := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis ((model i).monicDegree ℚ).ne_zero
  have hint : IsIntegral ℤ pb.gen := by
    refine ⟨(model i).poly ℤ, ((model i).monicDegree ℤ).monic, ?_⟩
    change aeval (AdjoinRoot.root f) ((model i).poly ℤ) = 0
    rw [← aeval_map_algebraMap ℚ, (model i).ratPoly]
    change aeval (AdjoinRoot.root f) f = 0
    exact (AdjoinRoot.aeval_eq (f := f) f).trans (AdjoinRoot.mk_self (f := f))
  have hmin := AdjoinRoot.minpoly_powerBasis_gen_of_monic ((model i).monicDegree ℚ).monic
  have hdeg := ((model i).monicDegree ℚ).natDegree_eq.trans hh.1
  have hdis := (power_basis_cubic_discr K pb hmin hdeg ((model i).monicDegree ℚ).monic).trans hpoly
  exact (Int.natAbs_le_of_dvd_ne_zero (power_basis_dvd K pb hint _ hdis)
    (Int.natAbs_pos.mp hh.2.1)).trans hh.2.2

end OMA.StageThreeCubicDiscriminant

#print axioms OMA.StageThreeCubicDiscriminant.model_degree
#print axioms OMA.StageThreeCubicDiscriminant.model_discr_le
#print axioms OMA.StageThreeCubicDiscriminant.model_power_basis_discr
