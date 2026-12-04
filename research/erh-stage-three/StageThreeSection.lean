import StageThreeStart

/-! The 27-term section and the inverse certificate used at radius 3/4. -/
noncomputable section
namespace OMA.StageThreeSection
open Polynomial PresentationAudit SiteCircleCriterion LocalRootCriterion
open scoped Polynomial

def sample (K : Type) [Field K] [NumberField K] : ℂ[X] :=
  (siteSection K 4).comp (C (((3/4 : ℝ) : ℂ)) * X)

theorem eval_four (K : Type) [Field K] [NumberField K] (z : ℂ) :
    (sample K).eval z = ∑ i ∈ Finset.range 27,
      ((((3/4 : ℝ)^i : ℝ) : ℂ) * GridConjugation.coeff K i) * z^i := by
  rw [sample, eval_comp]; simp only [eval_mul, eval_C, eval_X]
  change (∑ i ∈ Finset.range 27, C (GridConjugation.coeff K i)*X^i).eval _ = _
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_pow, Complex.ofReal_pow]
  apply Finset.sum_congr rfl; intro i _; ring

/-- Any polynomial inverse and any real error budget are allowed. The inequality is on
the center polynomial, and the first hypothesis bounds the mass of all coefficient errors. -/
theorem pass_four_of_mass (K : Type) [Field K] [NumberField K] (P Q : ℂ[X]) (δ : ℝ)
    (fit : coeffMass (P - sample K) ≤ δ)
    (cert : coeffMass (1-P*Q) + δ * coeffMass Q < 1) : Pass K (3/4) 4 := by
  apply (DiskEnvelope.zeroFree_iff_roots_outside _ (by norm_num : (0:ℝ) ≤ 3/4)).mp
  intro w hw hz
  let t : ℝ := 3/4
  have ht : 0 < t := by norm_num [t]
  let z := w/(t:ℂ)
  have hzn : ‖z‖ ≤ 1 := by
    simpa only [z, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_le_one ht] using hw
  have hwz : (t:ℂ)*z = w := by dsimp [z]; field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  have hzero : (sample K).eval z = 0 := by
    simpa only [sample, eval_comp, eval_mul, eval_C, eval_X, show ((3/4:ℝ):ℂ)*z = w from hwz] using hz
  have hp := (eval_le_mass (P - sample K) hzn).trans fit
  simp only [eval_sub, hzero, sub_zero] at hp
  have hq := eval_le_mass Q hzn
  have hrest := eval_le_mass (1-P*Q) hzn
  simp only [eval_sub, eval_one, eval_mul] at hrest
  have ht' := norm_add_le (1-P.eval z*Q.eval z) (P.eval z*Q.eval z)
  rw [sub_add_cancel, norm_one, norm_mul] at ht'
  have hprod := mul_le_mul hp hq (norm_nonneg _) ((norm_nonneg _).trans hp)
  exact (not_lt_of_ge (ht'.trans (add_le_add hrest hprod))) cert

end OMA.StageThreeSection
#print axioms OMA.StageThreeSection.eval_four
#print axioms OMA.StageThreeSection.pass_four_of_mass
