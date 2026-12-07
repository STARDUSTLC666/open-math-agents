import StageThreeCubicNumerics
import StageThreeCubicMass

/-! Unconditional 120-bit contour and coefficient precision for every cubic representative. -/
noncomputable section
namespace OMA.StageThreeCubicPrecision

open Polynomial NumberField StageThreeCoverage

/-- No mass hypothesis is needed for the verified cubic census. -/
theorem model_xi_coeff_error (i : Fin 68) (hi : 12 ≤ i.val) :
    letI : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
    let K := AdjoinRoot ((model i).poly ℚ)
    ∀ j : ℕ,
      ‖StageThreeCauchy.coeff (StageThreeCompletion.xi K) 2 j -
        StageThreeCauchy.coeff (StageThreeCubicGrid.xiApproximation K) 2 j‖ ≤ 1/2^120 := by
  let : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
  dsimp only
  apply StageThreeCubicNumerics.model_xi_coeff_error i hi
  exact StageThreeCubicMass.mass_le_eight _
    (StageThreeCubicDiscriminant.model_degree i hi).le

/-- The same unconditional precision holds on the whole closed unit disk. -/
theorem model_xi_disk_error (i : Fin 68) (hi : 12 ≤ i.val) :
    letI : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
    let K := AdjoinRoot ((model i).poly ℚ)
    ∀ s : ℂ, ‖s-2‖ ≤ 1 →
      ‖StageThreeCompletion.xi K s - StageThreeCubicGrid.xiApproximation K s‖ ≤ 1/2^120 := by
  let : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
  dsimp only
  intro s hs
  exact (StageThreeCubicGrid.xi_approximation_error _ hs).trans
    (StageThreeCubicBounds.xi_error_bound _
      (StageThreeCubicDiscriminant.model_discr_le i hi)
      (StageThreeCubicDiscriminant.model_degree i hi)
      (StageThreeCubicMass.mass_le_eight _ (StageThreeCubicDiscriminant.model_degree i hi).le))

end OMA.StageThreeCubicPrecision

#print axioms OMA.StageThreeCubicPrecision.model_xi_coeff_error
#print axioms OMA.StageThreeCubicPrecision.model_xi_disk_error
