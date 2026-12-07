import StageThreeCubicSquarefreeOrders
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Multiplication matrices for the displayed cubic generators. -/
noncomputable section
namespace OMA.StageThreeCubicOrderMatrix

open Polynomial NumberField Module Matrix
open StageThreeCoverage StageThreeFieldKernel StageThreeCubicDiscriminant
open StageThreeCubicSquarefreeOrders (K theta)
open scoped NumberField Matrix

def companion (q : Equation) : Matrix (Fin 3) (Fin 3) ℤ :=
  match q with
  | .cubic a b c => !![0, 0, -c; 1, 0, -b; 0, 1, -a]
  | _ => 0

def mat (q : Equation) (u v w : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  u • 1 + v • companion q + w • companion q ^ 2

def second {R : Type} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) : R :=
  M 0 0*M 1 1 - M 0 1*M 1 0 + M 0 0*M 2 2 - M 0 2*M 2 0 +
    M 1 1*M 2 2 - M 1 2*M 2 1

theorem charpoly_three {R : Type} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly = X^3 - C M.trace * X^2 + C (second M)*X - C M.det := by
  simp only [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.trace_fin_three, second]
  simp
  ring

theorem coeffs (M : Matrix (Fin 3) (Fin 3) ℤ) :
    M.charpoly.coeff 2 = -M.trace ∧ M.charpoly.coeff 1 = second M ∧
      M.charpoly.coeff 0 = -M.det := by
  rw [charpoly_three]
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C, coeff_X]
  norm_num

theorem leftMulMatrix_reindex {F : Type} [Field F] [NumberField F]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Basis ι ℚ F) (e : ι ≃ κ) (x : F) :
    Algebra.leftMulMatrix (b.reindex e) x = Matrix.reindex e e (Algebra.leftMulMatrix b x) := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul]

abbrev pb (i : Fin 68) := AdjoinRoot.powerBasis ((model i).monicDegree ℚ).ne_zero

theorem dim (i : Fin 68) (hi : 12 ≤ i.val) : (pb i).dim = 3 :=
  (pb i).finrank.symm.trans (model_degree i hi)

def basis (i : Fin 68) (hi : 12 ≤ i.val) : Basis (Fin 3) ℚ (K i) :=
  (pb i).basis.reindex (finCongr (dim i hi))

theorem companion_entry (q : Equation) (hq : q.degree = 3) (j k : Fin 3) :
    (if k.val+1 = 3 then -(q.poly ℚ).coeff j.val
      else if j.val = k.val+1 then 1 else 0) =
      (algebraMap ℤ ℚ) (companion q j k) := by
  cases q with
  | linear c => simp [Equation.degree] at hq
  | quadratic b c => simp [Equation.degree] at hq
  | cubic a b c =>
    fin_cases j <;> fin_cases k <;>
      simp only [Equation.poly, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] <;>
      norm_num [companion]

theorem generator_matrix (i : Fin 68) (hi : 12 ≤ i.val) :
    Algebra.leftMulMatrix (basis i hi) (theta i : K i) =
      (companion (model i)).map (algebraMap ℤ ℚ) := by
  change Algebra.leftMulMatrix (basis i hi) (pb i).gen = _
  rw [basis, leftMulMatrix_reindex]
  refine (congrArg (Matrix.reindex (finCongr (dim i hi)) (finCongr (dim i hi)))
    (PowerBasis.leftMulMatrix (pb i))).trans ?_
  have hmin : (pb i).minpolyGen = (model i).poly ℚ := by
    rw [PowerBasis.minpolyGen_eq]
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic ((model i).monicDegree ℚ).monic
  have hdeg : (model i).degree = 3 := by
    rw [← ((model i).monicDegree ℚ).natDegree_eq, ← finrank_quotient_span_eq_natDegree]
    exact model_degree i hi
  rw [hmin]
  ext j k
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    finCongr_symm_apply_coe, dim i hi, Matrix.map_apply]
  exact companion_entry (model i) hdeg j k

theorem element_matrix (i : Fin 68) (hi : 12 ≤ i.val) (u v w : ℤ) :
    Algebra.leftMulMatrix (basis i hi)
      ((u : K i)+(v : K i)*(theta i : K i)+(w : K i)*(theta i : K i)^2) =
      (mat (model i) u v w).map (algebraMap ℤ ℚ) := by
  rw [map_add, map_add, map_mul, map_mul, map_pow, generator_matrix]
  simp only [map_intCast, mat]
  change _ = (algebraMap ℤ ℚ).mapMatrix _
  rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_one, map_pow]
  simp only [zsmul_eq_mul, mul_one, RingHom.mapMatrix_apply]

end OMA.StageThreeCubicOrderMatrix

#print axioms OMA.StageThreeCubicOrderMatrix.charpoly_three
#print axioms OMA.StageThreeCubicOrderMatrix.coeffs
#print axioms OMA.StageThreeCubicOrderMatrix.generator_matrix
#print axioms OMA.StageThreeCubicOrderMatrix.element_matrix
