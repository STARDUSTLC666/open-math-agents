import Mathlib.Analysis.Complex.Liouville

/-! Transfer a uniform circle error to normalized Taylor coefficients. -/
noncomputable section
namespace OMA.StageThreeCauchy
open Metric

def coeff (f : ℂ → ℂ) (c : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f c / (n.factorial : ℂ)

theorem coeff_error {f g : ℂ → ℂ} {c : ℂ} {radius error : ℝ}
    (hr : 0 < radius) (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c)
    (hdiff : DiffContOnCl ℂ (f - g) (ball c radius))
    (hcircle : ∀ z ∈ sphere c radius, ‖f z - g z‖ ≤ error) (n : ℕ) :
    ‖coeff f c n - coeff g c n‖ ≤ error / radius^n := by
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hsub :
      coeff f c n - coeff g c n = iteratedDeriv n (f - g) c / (n.factorial : ℂ) := by
    rw [coeff, coeff, iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, sub_div]
  rw [hsub, norm_div, Complex.norm_natCast, div_le_iff₀ hn]
  calc
    _ ≤ (n.factorial : ℝ) * error / radius^n :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hdiff hcircle
    _ = error / radius^n * n.factorial := by ring

theorem unit_circle_coeff_error {f g : ℂ → ℂ} {c : ℂ} {error : ℝ}
    (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c)
    (hdiff : DiffContOnCl ℂ (f - g) (ball c 1))
    (hcircle : ∀ z ∈ sphere c 1, ‖f z - g z‖ ≤ error) (n : ℕ) :
    ‖coeff f c n - coeff g c n‖ ≤ error := by
  simpa using coeff_error zero_lt_one hf hg hdiff hcircle n

end OMA.StageThreeCauchy

#print axioms OMA.StageThreeCauchy.coeff_error
#print axioms OMA.StageThreeCauchy.unit_circle_coeff_error
