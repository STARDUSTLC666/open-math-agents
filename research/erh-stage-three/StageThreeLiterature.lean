import StageThreeCubicOrders
import Mathlib.NumberTheory.NumberField.CMField

/-! Apply the conclusions of Liu, arXiv:2612.00545v2, as explicit premises.
The continuation predicate follows the companion Lean project at
`3f71ab605565308bf9434b48fa0ca38173072cf0`, `src/Statements.lean`.
The resulting Taylor statements concern sufficiently large truncation indices. -/

noncomputable section
namespace OMA.StageThreeLiterature

open Complex Filter Set NumberField NumberField.InfinitePlace Polynomial
open CayleyCritical ExactRadius LocalRootCriterion LocalRootLimit PresentationTests
open StageThreeCoverage StageThreeCubicDiscriminant StageThreeCubicOrders
open StageThreeCubicSquarefreeOrders (K)
open scoped Topology

/-- The exact continuation and zero statement exported by the companion Lean project. -/
def DedekindZetaZerosOnLine (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ Z : ℂ → ℂ, ERH.IsDedekindZeta F Z ∧
    ∀ s : ℂ, 0 < s.re → s ≠ 1 → Z s = 0 → s.re = 1 / 2

def TotallyRealZerosOnLine : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], DedekindZetaZerosOnLine F

def CMZerosOnLine : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], DedekindZetaZerosOnLine F

theorem continuations_agree (F : Type) [Field F] [NumberField F]
    {Z₁ Z₂ : ℂ → ℂ} (h₁ : ERH.IsDedekindZeta F Z₁) (h₂ : ERH.IsDedekindZeta F Z₂) :
    Set.EqOn Z₁ Z₂ ({1}ᶜ : Set ℂ) := by
  apply (h₁.1.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (h₂.1.analyticOnNhd isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
    (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
  have hnear : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  exact hnear.mono fun z hz => (h₁.2 z hz).trans (h₂.2 z hz).symm

theorem field_erh (F : Type) [Field F] [NumberField F] (h : DedekindZetaZerosOnLine F) :
    ERH.ExtendedRiemannHypothesis F := by
  obtain ⟨Z₀, h₀, hline⟩ := h
  intro Z hZ z hpos hlt hz
  have hne : z ≠ 1 := by rintro rfl; norm_num at hlt
  exact hline z hpos hne ((continuations_agree F h₀ hZ hne).trans hz)

theorem threshold_of_field_erh (F : Type) [Field F] [NumberField F]
    (h : ERH.ExtendedRiemannHypothesis F) : threshold F = 1 := by
  refine le_antisymm (threshold_bounds F).2 ((open_iff_le F le_rfl).mp ?_)
  intro w hw hz
  have hright : 1 / 2 < (criticalPoint w).re := image_halfplane.mp ⟨w, hw, rfl⟩
  have hleft := zeros_left F (show criticalPoint w ∈ zeros F from hz)
  have hzero : canonicalZeta F (criticalPoint w) = 0 := by rw [canonicalZeta, hz, zero_div]
  have hline := h _ (canonical_isDedekindZeta F) _ (by linarith) hleft hzero
  exact hright.ne' hline

/-- Under the literature inputs, the exact site assertion reduces to the other fields. -/
theorem site_h2_iff_remaining (hreal : TotallyRealZerosOnLine) (hcm : CMZerosOnLine) :
    SiteH2 ↔ ∀ (F : Type) [Field F] [NumberField F],
      ¬ IsTotallyReal F → ¬ IsCMField F → threshold F = 1 := by
  constructor
  · intro h F _ _ _ _
    exact (all_site_radii_iff F).mp (h F)
  · intro h F _ _
    apply (all_site_radii_iff F).mpr
    by_cases hR : IsTotallyReal F
    · let _ := hR
      exact threshold_of_field_erh F (field_erh F (hreal F))
    · by_cases hC : IsCMField F
      · let _ := hC
        exact threshold_of_field_erh F (field_erh F (hcm F))
      · exact h F hR hC

private theorem small_degree_covered (F : Type) [Field F] [NumberField F]
    (hd : Module.finrank ℚ F ≤ 2) : IsTotallyReal F ∨ IsCMField F := by
  have h := card_add_two_mul_card_eq_rank F
  by_cases hc : nrComplexPlaces F = 0
  · exact Or.inl (nrComplexPlaces_eq_zero_iff.mp hc)
  · have hq : Module.finrank ℚ F = 2 := by omega
    have hR : nrRealPlaces F = 0 := by omega
    let _ : IsTotallyComplex F := nrRealPlaces_eq_zero_iff.mp hR
    let _ : Algebra.IsQuadraticExtension ℚ F := ⟨hq⟩
    exact Or.inr (IsCMField.ofCMExtension ℚ F)

private theorem noncubic_degree : ∀ j : Fin 12,
    (model ⟨j.val, j.isLt.trans (by decide)⟩).degree ≤ 2 := by decide +kernel

/-- The sign of the proved field discriminant determines the exact cubic signature. -/
theorem cubic_signature (i : Fin 68) (hi : 12 ≤ i.val) :
    if 0 < discValue (model i) then
      nrRealPlaces (K i) = 3 ∧ nrComplexPlaces (K i) = 0
    else nrRealPlaces (K i) = 1 ∧ nrComplexPlaces (K i) = 1 := by
  have h := card_add_two_mul_card_eq_rank (K i)
  rw [model_degree i hi] at h
  have hs := sign_discr (K i)
  rw [model_discr_eq i hi] at hs
  have hne : discValue (model i) ≠ 0 := model_discr_eq i hi ▸ discr_ne_zero (K i)
  by_cases hc : nrComplexPlaces (K i) = 0
  · have hpos : 0 < discValue (model i) := by
      by_contra! hn
      have hs' := Int.sign_eq_neg_one_of_neg (lt_of_le_of_ne hn hne)
      rw [hc, pow_zero, hs'] at hs
      norm_num at hs
    exact if_pos hpos ▸ ⟨by omega, hc⟩
  · have hc1 : nrComplexPlaces (K i) = 1 := by omega
    have hnot : ¬ 0 < discValue (model i) := by
      intro hp
      rw [hc1, pow_one, Int.sign_eq_one_of_pos hp] at hs
      norm_num at hs
    exact if_neg hnot ▸ ⟨by omega, hc1⟩

/-- The cubic rows with one real place and one pair of complex embeddings. -/
def mixedRows : Finset (Fin 68) :=
  Finset.univ.filter fun i => 12 ≤ i.val ∧ discValue (model i) < 0

theorem mixed_count : mixedRows.card = 46 := by decide +kernel

theorem cubic_mixed_iff_uncovered (i : Fin 68) (hi : 12 ≤ i.val) :
    i ∈ mixedRows ↔ ¬ IsTotallyReal (K i) ∧ ¬ IsCMField (K i) := by
  have hs := cubic_signature i hi
  have hne : discValue (model i) ≠ 0 := model_discr_eq i hi ▸ discr_ne_zero (K i)
  by_cases h : 0 < discValue (model i)
  · have hR : IsTotallyReal (K i) := nrComplexPlaces_eq_zero_iff.mp ((if_pos h ▸ hs).2)
    simp [mixedRows, not_lt_of_ge h.le, hR]
  · have hp : discValue (model i) < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
    have hsig := if_neg h ▸ hs
    have hR : ¬ IsTotallyReal (K i) := by
      rw [← nrComplexPlaces_eq_zero_iff, hsig.2]
      decide
    have hC : ¬ IsCMField (K i) := by
      intro hcm
      let _ := hcm
      have hz := IsTotallyComplex.nrRealPlaces_eq_zero (K i)
      omega
    simp [mixedRows, hi, hp, hR, hC]

/-- One common tail at radius `3/4` follows from the two literature inputs and
eventual passage for the 46 mixed-signature cubics. -/
theorem stage_three_late_of_mixed (hreal : TotallyRealZerosOnLine) (hcm : CMZerosOnLine)
    (hmixed : ∀ i ∈ mixedRows, Late (K i) (3/4)) : ∀ᶠ n : ℕ in atTop, stage 3 n := by
  have hlocal (i : Fin 68) : Late (K i) (3/4) := by
    by_cases h : i ∈ mixedRows
    · exact hmixed i h
    · have hcovered : IsTotallyReal (K i) ∨ IsCMField (K i) := by
        by_cases hi : i.val < 12
        · apply small_degree_covered
          calc
            Module.finrank ℚ (K i) = ((model i).poly ℚ).natDegree :=
              finrank_quotient_span_eq_natDegree
            _ = (model i).degree := ((model i).monicDegree ℚ).natDegree_eq
            _ ≤ 2 := noncubic_degree ⟨i.val, hi⟩
        · by_contra! hout
          exact h ((cubic_mixed_iff_uncovered i (by omega)).mpr hout)
      have hZ : DedekindZetaZerosOnLine (K i) := by
        rcases hcovered with hR | hC
        · let _ := hR
          exact hreal _
        · let _ := hC
          exact hcm _
      exact late_below (K i) (by norm_num)
        ((by norm_num : (3:ℝ)/4 < 1).trans_eq (threshold_of_field_erh _ (field_erh _ hZ)).symm)
  filter_upwards [Filter.eventually_all.mpr hlocal] with n hn
  exact stage_of_models n hn

/-- The cubic of field discriminant `-23` already has an unconditional analytic
disk proof in the earlier height estimate. -/
theorem neg23_late : Late (K 46) (3/4) := by
  have hd := model_degree 46 (by decide)
  have hD : (discr (K 46)).natAbs ≤ 23 := by
    rw [model_discr_eq 46 (by decide)]
    decide +kernel
  have hp := CayleyCertificates.small_cubic (K 46) hd hD
  rw [show subradius 3 = (3:ℝ)/4 by norm_num [subradius]] at hp
  have hc := (CayleyCertificates.eventually_passes_iff (K 46)
    (r := 3/4) (by norm_num) (by norm_num)).mp hp
  exact late_of_closed _ (by norm_num) (by norm_num) hc

def remainingRows : Finset (Fin 68) := mixedRows.erase 46

theorem remaining_count : remainingRows.card = 45 := by decide +kernel

theorem stage_three_late_of_remaining (hreal : TotallyRealZerosOnLine) (hcm : CMZerosOnLine)
    (hrest : ∀ i ∈ remainingRows, Late (K i) (3/4)) : ∀ᶠ n : ℕ in atTop, stage 3 n := by
  apply stage_three_late_of_mixed hreal hcm
  intro i hi
  by_cases he : i = 46
  · subst i
    exact neg23_late
  · exact hrest i (Finset.mem_erase.mpr ⟨he, hi⟩)

end OMA.StageThreeLiterature

#print axioms OMA.StageThreeLiterature.continuations_agree
#print axioms OMA.StageThreeLiterature.field_erh
#print axioms OMA.StageThreeLiterature.threshold_of_field_erh
#print axioms OMA.StageThreeLiterature.site_h2_iff_remaining
#print axioms OMA.StageThreeLiterature.cubic_signature
#print axioms OMA.StageThreeLiterature.mixed_count
#print axioms OMA.StageThreeLiterature.cubic_mixed_iff_uncovered
#print axioms OMA.StageThreeLiterature.stage_three_late_of_mixed
#print axioms OMA.StageThreeLiterature.neg23_late
#print axioms OMA.StageThreeLiterature.remaining_count
#print axioms OMA.StageThreeLiterature.stage_three_late_of_remaining
