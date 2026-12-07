import StageThreeSection
import StageTwoKernel

/-! A checked integer inverse converts dyadic Taylor coefficient intervals into a disk exclusion. -/
noncomputable section
namespace OMA.StageThreeInverse
open Polynomial StageTwoKernel
open PresentationTests SiteCircleCriterion LocalRootCriterion
open scoped Polynomial ComplexConjugate

def scaled (K : Type) [Field K] [NumberField K] (j : ℕ) : ℂ :=
  (((3/4 : ℝ)^j : ℝ) : ℂ) * GridConjugation.coeff K j

theorem scaled_real (K : Type) [Field K] [NumberField K] (j : ℕ) : (scaled K j).im = 0 := by
  have h := GridConjugation.coeff_conj K j
  change conj (GridConjugation.coeff K j) = _ at h
  exact Complex.conj_eq_iff_im.mp (by simp only [scaled, map_mul, Complex.conj_ofReal, h])

def InBox (r : Row) (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (j : ℕ) (hj : j < r.floors.length),
    (r.floors[j] : ℝ) ≤ 2^r.bits * (scaled K j).re ∧
    2^r.bits * (scaled K j).re ≤ (r.floors[j] : ℝ) + 1

private theorem fits_of_box (r : Row) (K : Type) [Field K] [NumberField K] (h : InBox r K) :
    Fits (scale r) (centers r) (scaled K) := by
  intro j hj
  have hj' : j < r.floors.length := by simpa only [centers, List.length_map] using hj
  let x := (scaled K j).re
  let k := r.floors[j]
  have he : (2:ℂ)^(r.bits+1)*(x:ℂ) - ((2*k+1:ℤ):ℂ) =
      (((2:ℝ)^(r.bits+1)*x - (2*(k:ℝ)+1):ℝ):ℂ) := by push_cast; rfl
  have hb : ‖(2:ℂ)^(r.bits+1)*(x:ℂ) - ((2*k+1:ℤ):ℂ)‖ ≤ 1 := by
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le, pow_succ]
    constructor <;> linarith only [(h j hj').1, (h j hj').2]
  have hx : ((scaled K j).re : ℂ) = scaled K j :=
    Complex.ext rfl (by simp [scaled_real])
  simpa only [x, k, hx, scale, centers, List.getElem_map, Int.cast_pow, Int.cast_ofNat] using hb

theorem pass_of_box (r : Row) (hlen : r.floors.length = 27) (hok : OK r)
    (K : Type) [Field K] [NumberField K] (h : InBox r K) : Pass K (3/4) 4 := by
  apply (DiskEnvelope.zeroFree_iff_roots_outside _ (by norm_num : (0:ℝ) ≤ 3/4)).mp
  intro w hw
  let t : ℝ := 3/4
  have ht : 0 < t := by norm_num [t]
  let z := w/(t:ℂ)
  have hzn : ‖z‖ ≤ 1 := by
    simpa only [z, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_le_one ht] using hw
  have hwz : (t:ℂ)*z = w := by dsimp [z]; field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  have hcenter : (centers r).length = 27 := by simpa only [centers, List.length_map] using hlen
  have hbound : bound r < (denominator r).natAbs := by unfold OK at hok; omega
  have hn := certified_nonzero r hbound (scaled K) (fits_of_box r K h) hzn
  rw [hcenter, evalN_sum] at hn
  have he : (StageThreeSection.sample K).eval z = (siteSection K 4).eval w := by
    rw [StageThreeSection.sample, eval_comp]
    simp only [eval_mul, eval_C, eval_X, show ((3/4:ℝ):ℂ)*z = w from hwz]
  rw [← he, StageThreeSection.eval_four]
  exact hn

/-- The degree-one constant has the same scaling in stages two and three. -/
theorem degree_one_constant (K : Type) [Field K] [NumberField K]
    (h : Module.finrank ℚ K = 1) : scaled K 0 = ((Real.pi^2/6 : ℝ) : ℂ) := by
  rw [← StageTwoInputs.degree_one_value K h]
  simp [scaled, StageTwoInputs.scaled]

end OMA.StageThreeInverse

#print axioms OMA.StageThreeInverse.pass_of_box
#print axioms OMA.StageThreeInverse.degree_one_constant