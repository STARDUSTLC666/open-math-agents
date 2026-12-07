import StageThreeCubicBounds
import StageThreeCubicCoefficients
import StageThreeCubicDiscriminant

/-! A single remaining mass hypothesis gives the cubic completed-zeta
coefficient error at the precision required by the external interval replay. -/
noncomputable section
namespace OMA.StageThreeCubicNumerics

open Polynomial NumberField StageThreeCoverage

/-- The same error budget works for every completed-zeta Taylor coefficient
in all 56 cubic representatives, assuming their absolute mass bound. -/
theorem model_xi_coeff_error (i : Fin 68) (hi : 12 ≤ i.val) :
    letI : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
    let K := AdjoinRoot ((model i).poly ℚ)
    StageThreeCubicDirichlet.mass K 2 ≤ 8 → ∀ j : ℕ,
      ‖StageThreeCauchy.coeff (StageThreeCompletion.xi K) 2 j -
        StageThreeCauchy.coeff (StageThreeCubicGrid.xiApproximation K) 2 j‖ ≤ 1/2^120 := by
  let : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
  dsimp only
  intro hm j
  exact (StageThreeCubicCoefficients.xi_coeff_error _ j).trans
    (StageThreeCubicBounds.xi_error_bound _
      (StageThreeCubicDiscriminant.model_discr_le i hi)
      (StageThreeCubicDiscriminant.model_degree i hi) hm)

end OMA.StageThreeCubicNumerics

#print axioms OMA.StageThreeCubicNumerics.model_xi_coeff_error
