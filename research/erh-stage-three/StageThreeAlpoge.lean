import StageThreeLiterature

/-! The ERH statement in Alpöge's public `statements_only.tar.gz` and its
connection to the exact Left to Solve statements. The archive's theorem body
is a placeholder. This module uses only the proposition. -/

noncomputable section
namespace OMA.StageThreeAlpoge

open Complex Filter NumberField ExactRadius CayleyCritical CayleyCertificates
open CayleyFiniteGrid CayleySections LocalRootCriterion LocalRootLimit PresentationTests
open scoped Topology

/-- `ExtendedRiemannHypothesis.Statement` in the public archive. -/
def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

theorem statement_iff_erh : Statement ↔
    ∀ (F : Type) [Field F] [NumberField F], ERH.ExtendedRiemannHypothesis F := by
  constructor
  · intro h F _ _
    obtain ⟨Z, hdiff, hright, hzero⟩ := h F
    let f (s : ℂ) := Z s / (s - 1)
    have hf : ERH.IsDedekindZeta F f := by
      constructor
      · intro s hs
        exact ((hdiff s).div (differentiableAt_id.sub_const (1 : ℂ))
          (sub_ne_zero.mpr (show s ≠ 1 from hs))).differentiableWithinAt
      · intro s hs
        have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
        change Z s / (s - 1) = _
        rw [hright s hs, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1)]
    apply StageThreeLiterature.field_erh F ⟨f, hf, ?_⟩
    intro s hs hs1 hz
    exact hzero s hs ((div_eq_zero_iff.mp hz).resolve_right (sub_ne_zero.mpr hs1))
  · intro h F _ _
    refine ⟨entireReg F, entireReg_diff F, (CayleyFields.boundary F).1, ?_⟩
    intro s hs hz
    have hz' : canonicalZeta F s = 0 := by rw [canonicalZeta, hz, zero_div]
    exact h F _ (canonical_isDedekindZeta F) s hs (zeros_left F hz) hz'

/-- The original, unrestricted root-exclusion child is equivalent to Alpöge's statement. -/
theorem statement_iff_root_child : Statement ↔ SiteH2 := by
  rw [statement_iff_erh]
  constructor
  · intro h F _ _
    exact (all_site_radii_iff F).mpr (StageThreeLiterature.threshold_of_field_erh F (h F))
  · intro h
    apply ExactRadius.site_h2_iff_erh.mp
    intro F _ _
    apply (three_halves_iff F).mpr
    intro z hz
    by_contra! hright
    obtain ⟨w, hw, rfl⟩ := image_halfplane.mpr hright
    have hthreshold := (all_site_radii_iff F).mp (h F)
    have hopen : OpenFree F 1 := (open_iff_le F le_rfl).mpr hthreshold.ge
    exact hopen w hw hz

private def siteCoeff (F : Type) [Field F] [NumberField F] (j : ℕ) : ℂ :=
  let T := fun w : ℂ => (2+w)/(1-w)
  let G := fun w : ℂ => (1-w)^(Module.finrank ℚ F + 5) * ((T w-1)*dedekindZeta F (T w))
  iteratedDeriv j G 0 / j.factorial

private theorem coeff_eq (F : Type) [Field F] [NumberField F] : a F = siteCoeff F := by
  have hfun : (fun w : ℂ =>
      (1-w)^(CayleyHigher.order F) * CayleyRecurrence.raw F (criticalPoint w)) =ᶠ[𝓝 0]
      (fun w : ℂ => (1-w)^(Module.finrank ℚ F + 5) *
        (((2+w)/(1-w)-1)*dedekindZeta F ((2+w)/(1-w)))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (zero_lt_one : (0 : ℝ) < 1)] with w hw
    rw [critical_formula (mem_ball_zero_iff.mp hw)]
    rfl
  funext j
  exact congrArg (fun v : ℂ => v / j.factorial) (hfun.iteratedDeriv_eq j)

open R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1 in
/-- A full proof of Alpöge's statement also yields the exact desk grid goal. -/
theorem exact_desk_of_statement (h : Statement) : H2 := by
  intro F _ _
  dsimp only
  intro m q _ L
  have hr : 0 ≤ subradius m := by unfold subradius; positivity
  have hr1 : subradius m < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hfield := statement_iff_erh.mp h F
  have hthreshold := StageThreeLiterature.threshold_of_field_erh F hfield
  have hclosed := (closed_iff_lt F hr hr1).mpr (hr1.trans_eq hthreshold.symm)
  have hpass := (eventually_passes_iff F hr hr1).mpr hclosed
  obtain ⟨n, hn, hp⟩ := ((eventually_ge_atTop L).and hpass).exists
  refine ⟨n, hn, ?_⟩
  intro j hj k hk _ hw
  have hk' : k ∈ Finset.Icc (-(mesh n : ℤ)) (mesh n) := by
    have h := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨(neg_nonpos.mpr (Int.natCast_nonneg _)).trans h.1, h.2⟩
  have hg := hp j hj k hk' hw
  rw [coeff_eq F] at hg
  exact hg

end OMA.StageThreeAlpoge

#print axioms OMA.StageThreeAlpoge.statement_iff_erh
#print axioms OMA.StageThreeAlpoge.statement_iff_root_child
#print axioms OMA.StageThreeAlpoge.exact_desk_of_statement
