import StageThreeConditional

/-! The same integer inverses tolerate a substantially wider coefficient budget. -/
noncomputable section
namespace OMA.StageThreeBudget
open StageTwoKernel StageThreeCoverage StageThreeInverseChecks StageThreeInverse
open Polynomial LocalRootCriterion PresentationTests
open scoped Polynomial

/-- l¹ residual in integer units, including the error budget for each input coefficient. -/
def BudgetOK (r : Row) (units : ℕ) : Prop :=
  mass (err r) + r.floors.length * units * mass r.inverse < (denominator r).natAbs

instance (r : Row) (units : ℕ) : Decidable (BudgetOK r units) := by
  unfold BudgetOK
  infer_instance

private theorem horner_error (s : ℤ) (a : List ℤ) (b : ℕ → ℂ) (units : ℝ)
    (fit : ∀ (i : ℕ) (hi : i < a.length), ‖(s:ℂ)*b i - (a[i]:ℂ)‖ ≤ units)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖(s:ℂ)*evalN a.length b z - ieval a z‖ ≤ a.length * units := by
  induction a generalizing b with
  | nil => simp [evalN, ieval]
  | cons x xs ih =>
    have h0 := fit 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ht := ih (fun i => b (i+1)) (fun i hi => fit (i+1) (by simpa using hi))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, evalN, ieval]
    calc
      _ = ‖((s:ℂ)*b 0 - x) + z*((s:ℂ)*evalN xs.length (fun i => b (i+1)) z - ieval xs z)‖ := by
        congr 1
        ring
      _ ≤ _ := (norm_add_le _ _).trans (by
        rw [norm_mul]
        have hh := (mul_le_of_le_one_left (norm_nonneg _) hz).trans ht
        linarith only [h0, hh])

private theorem nonzero (r : Row) (units : ℕ) (ok : BudgetOK r units) (b : ℕ → ℂ)
    (fit : ∀ (j : ℕ) (hj : j < (centers r).length),
      ‖(scale r:ℂ)*b j - ((centers r)[j]:ℂ)‖ ≤ units)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : evalN (centers r).length b z ≠ 0 := by
  intro hzero
  have hp := horner_error (scale r) (centers r) b units fit hz
  rw [hzero, mul_zero, zero_sub, norm_neg] at hp
  have hq := mass_eval r.inverse hz
  have he := mass_eval (err r) hz
  let M := denominator r
  have heq : ieval (err r) z = (M:ℂ) - ieval (centers r) z * ieval r.inverse z := by
    rw [err, plus_eval, scale_eval, times_eval]
    simp [ieval]
    ring
  rw [heq] at he
  have htri := norm_add_le ((M:ℂ) - ieval (centers r) z * ieval r.inverse z)
    (ieval (centers r) z * ieval r.inverse z)
  rw [sub_add_cancel, norm_mul] at htri
  have hmass := htri.trans (add_le_add he (mul_le_mul hp hq (norm_nonneg _) (by positivity)))
  have hn : ‖(M:ℂ)‖ = (M.natAbs:ℝ) := by
    simp [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
  rw [hn] at hmass
  rcases show _ < (M.natAbs : ℝ) from (by exact_mod_cast ok :
      (↑(mass (err r) + r.floors.length * units * mass r.inverse) : ℝ) < (M.natAbs : ℝ)) with h
  push_cast at h
  simp only [centers, List.length_map] at hmass
  exact (not_lt_of_ge hmass) h

/-- The scaled target coefficient is within two to the power minus eighteen of its center. -/
def FitsCoarse (r : Row) (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (j : ℕ) (hj : j < (centers r).length),
    ‖scaled K j - ((centers r)[j]:ℂ)/(2^33)‖ ≤ 1/2^18

theorem pass_of_coarse (r : Row) (hlen : r.floors.length = 27) (hbits : r.bits = 32)
    (hok : BudgetOK r 32768) (K : Type) [Field K] [NumberField K] (h : FitsCoarse r K) :
    Pass K (3/4) 4 := by
  have hc : (scale r:ℂ) = 2^33 := by norm_num [scale, hbits]
  have fit (j : ℕ) (hj : j < (centers r).length) :
      ‖(scale r:ℂ)*scaled K j - ((centers r)[j]:ℂ)‖ ≤ (32768:ℝ) := by
    have he : (2:ℂ)^33 * scaled K j - ((centers r)[j]:ℂ) =
        2^33 * (scaled K j - ((centers r)[j]:ℂ)/2^33) := by ring
    rw [hc, he, norm_mul, norm_pow, Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left (h j hj) (by positivity)).trans (by norm_num)
  apply (DiskEnvelope.zeroFree_iff_roots_outside _ (by norm_num : (0:ℝ) ≤ 3/4)).mp
  intro w hw
  let t : ℝ := 3/4
  have ht : 0 < t := by norm_num [t]
  let z := w/(t:ℂ)
  have hzn : ‖z‖ ≤ 1 := by
    simpa only [z, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_le_one ht] using hw
  have hwz : (t:ℂ)*z = w := by dsimp [z]; field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  have hcenter : (centers r).length = 27 := by simpa only [centers, List.length_map] using hlen
  have hn := nonzero r 32768 hok (scaled K) (by simpa using fit) hzn
  rw [hcenter, evalN_sum] at hn
  have he : (StageThreeSection.sample K).eval z = (SiteCircleCriterion.siteSection K 4).eval w := by
    rw [StageThreeSection.sample, eval_comp]
    simp only [eval_mul, eval_C, eval_X, show ((3/4:ℝ):ℂ)*z = w from hwz]
  rw [← he, StageThreeSection.eval_four]
  exact hn

section
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
private theorem batch0 : ∀ j : Fin 4, BudgetOK (rowAt (0+j.val)) 32768 := by decide +kernel
private theorem batch1 : ∀ j : Fin 4, BudgetOK (rowAt (4+j.val)) 32768 := by decide +kernel
private theorem batch2 : ∀ j : Fin 4, BudgetOK (rowAt (8+j.val)) 32768 := by decide +kernel
private theorem batch3 : ∀ j : Fin 4, BudgetOK (rowAt (12+j.val)) 32768 := by decide +kernel
private theorem batch4 : ∀ j : Fin 4, BudgetOK (rowAt (16+j.val)) 32768 := by decide +kernel
private theorem batch5 : ∀ j : Fin 4, BudgetOK (rowAt (20+j.val)) 32768 := by decide +kernel
private theorem batch6 : ∀ j : Fin 4, BudgetOK (rowAt (24+j.val)) 32768 := by decide +kernel
private theorem batch7 : ∀ j : Fin 4, BudgetOK (rowAt (28+j.val)) 32768 := by decide +kernel
private theorem batch8 : ∀ j : Fin 4, BudgetOK (rowAt (32+j.val)) 32768 := by decide +kernel
private theorem batch9 : ∀ j : Fin 4, BudgetOK (rowAt (36+j.val)) 32768 := by decide +kernel
private theorem batch10 : ∀ j : Fin 4, BudgetOK (rowAt (40+j.val)) 32768 := by decide +kernel
private theorem batch11 : ∀ j : Fin 4, BudgetOK (rowAt (44+j.val)) 32768 := by decide +kernel
private theorem batch12 : ∀ j : Fin 4, BudgetOK (rowAt (48+j.val)) 32768 := by decide +kernel
private theorem batch13 : ∀ j : Fin 4, BudgetOK (rowAt (52+j.val)) 32768 := by decide +kernel
private theorem batch14 : ∀ j : Fin 4, BudgetOK (rowAt (56+j.val)) 32768 := by decide +kernel
private theorem batch15 : ∀ j : Fin 4, BudgetOK (rowAt (60+j.val)) 32768 := by decide +kernel
private theorem batch16 : ∀ j : Fin 4, BudgetOK (rowAt (64+j.val)) 32768 := by decide +kernel
end

theorem checked_coarse (i : Fin 68) : BudgetOK (rowAt i.val) 32768 := by
  have h : ∀ (q : Fin 17) (k : Fin 4), BudgetOK (rowAt (q.val*4+k.val)) 32768 := by
    intro ⟨q,hq⟩ k
    change BudgetOK (rowAt (q*4+k.val)) 32768
    interval_cases q
    · exact batch0 k
    · exact batch1 k
    · exact batch2 k
    · exact batch3 k
    · exact batch4 k
    · exact batch5 k
    · exact batch6 k
    · exact batch7 k
    · exact batch8 k
    · exact batch9 k
    · exact batch10 k
    · exact batch11 k
    · exact batch12 k
    · exact batch13 k
    · exact batch14 k
    · exact batch15 k
    · exact batch16 k
  have hi := i.isLt
  have hq : i.val / 4 < 17 := by omega
  have hr : i.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have h' := h ⟨i.val / 4,hq⟩ ⟨i.val % 4,hr⟩
  change BudgetOK (rowAt (i.val / 4 * 4 + i.val % 4)) 32768 at h'
  rwa [show i.val / 4 * 4 + i.val % 4 = i.val by omega] at h'

def CoarseInputs : Prop := ∀ i : Fin 68,
  letI : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
  FitsCoarse (rowAt i.val) (AdjoinRoot ((model i).poly ℚ))

theorem stage_of_coarse (h : CoarseInputs) : stage 3 4 := by
  apply stage_of_models
  intro i
  let : Fact (Irreducible ((model i).poly ℚ)) := ⟨model_irreducible i⟩
  exact pass_of_coarse _ (checked i).2.1 (checked i).2.2 (checked_coarse i) _ (h i)

end OMA.StageThreeBudget

#print axioms OMA.StageThreeBudget.pass_of_coarse
#print axioms OMA.StageThreeBudget.checked_coarse
#print axioms OMA.StageThreeBudget.stage_of_coarse
