import DedekindThetaAudit

/-! An entire symmetric completion with polynomial bounds on every finite vertical strip. -/
noncomputable section
namespace OMA.StageThreeCompletion
open Complex NumberField NumberField.Units NumberField.InfinitePlace Set MeasureTheory
open DedekindMellin (completion kernel kernel_local kernel_decay kernel_hasMellin)
open scoped NumberField MeasureTheory

variable (K : Type) [Field K] [NumberField K]

def thetaConstant : ℂ :=
  ((2 : ℝ) ^ (nrRealPlaces K + nrComplexPlaces K) * regulator K * classNumber K / torsionOrder K : ℝ)

def pair : WeakFEPair ℂ where
  f := fun x => kernel K x + thetaConstant K
  g := fun x => kernel K x + thetaConstant K
  f₀ := thetaConstant K
  g₀ := thetaConstant K
  k := 1
  ε := 1
  hk := zero_lt_one
  hε := one_ne_zero
  hf_int := (kernel_local K).add (locallyIntegrableOn_const (thetaConstant K))
  hg_int := (kernel_local K).add (locallyIntegrableOn_const (thetaConstant K))
  hf_top := fun r => by simpa using kernel_decay K r
  hg_top := fun r => by simpa using kernel_decay K r
  h_feq := fun x hx => by
    have hk : HeckeExpansion.DedekindMellin.kernel K = kernel K := rfl
    simpa only [Real.rpow_one, smul_eq_mul, one_mul, thetaConstant, hk] using ThetaAudit.theta (K := K) hx

private theorem pair_symm : (pair K).symm = pair K := by simp [WeakFEPair.symm, pair]

def xi (s : ℂ) : ℂ := s*(s-1)*(pair K).Λ₀ s + thetaConstant K

theorem entire : Differentiable ℂ (xi K) := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    (pair K).differentiable_Λ₀).add_const _

theorem reflection (s : ℂ) : xi K (1-s) = xi K s := by
  have h := (pair K).functional_equation₀ s
  rw [pair_symm K] at h
  change (pair K).Λ₀ (1-s) = (1:ℂ) • (pair K).Λ₀ s at h
  simp only [one_smul] at h
  unfold xi
  rw [h]
  ring

theorem agrees {s : ℂ} (hs : 1 < s.re) : xi K s = s*(s-1)*completion K s := by
  have h := (pair K).hasMellin (s := s) hs
  have he : (pair K).Λ s = completion K s := by
    have h' : mellin (kernel K) s = (pair K).Λ s := by
      simpa only [pair, add_sub_cancel_right] using h.2
    exact h'.symm.trans (kernel_hasMellin K hs).2
  have hs0 : s ≠ 0 := by intro e; norm_num [e] at hs
  have hs1 : s ≠ 1 := by intro e; norm_num [e] at hs
  have hn : (1:ℂ)-s ≠ 0 := sub_ne_zero.mpr hs1.symm
  rw [xi, ← he, WeakFEPair.Λ]
  change s*(s-1)*(pair K).Λ₀ s + thetaConstant K =
    s*(s-1)*((pair K).Λ₀ s - (1/s)*thetaConstant K - (1/(1-s))*thetaConstant K)
  field_simp [hs0, hn]
  ring

private theorem norm_mellin_bound {f : ℝ → ℂ} {a b : ℝ}
    (ha : MellinConvergent f (a:ℂ)) (hb : MellinConvergent f (b:ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re ∈ Icc a b → ‖mellin f s‖ ≤ C := by
  let mu := volume.restrict (Ioi (0:ℝ))
  let F (s : ℂ) (x : ℝ) := (x:ℂ)^(s-1) • f x
  let g (x : ℝ) := ‖F a x‖ + ‖F b x‖
  have hga : Integrable (F a) mu := ha
  have hgb : Integrable (F b) mu := hb
  have hg : Integrable g mu := hga.norm.add hgb.norm
  refine ⟨∫ x, g x ∂mu, integral_nonneg (fun x => add_nonneg (norm_nonneg _) (norm_nonneg _)), ?_⟩
  intro s hs
  change ‖∫ x, F s x ∂mu‖ ≤ _
  apply norm_integral_le_of_norm_le hg
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  have ht (z : ℂ) : ‖F z x‖ = x^(z.re-1)*‖f x‖ := by
    change ‖(x:ℂ)^(z-1) • f x‖ = _
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hx', sub_re, one_re]
  by_cases hone : 1 ≤ x
  · have hpow := Real.rpow_le_rpow_of_exponent_le hone (show s.re-1 ≤ b-1 by linarith [hs.2])
    have hnorm : ‖F s x‖ ≤ ‖F b x‖ := by
      rw [ht, ht, ofReal_re]
      exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    exact hnorm.trans (le_add_of_nonneg_left (norm_nonneg _))
  · have hpow := Real.rpow_le_rpow_of_exponent_ge hx' (le_of_not_ge hone)
      (show a-1 ≤ s.re-1 by linarith [hs.1])
    have hnorm : ‖F s x‖ ≤ ‖F a x‖ := by
      rw [ht, ht, ofReal_re]
      exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    exact hnorm.trans (le_add_of_nonneg_right (norm_nonneg _))

theorem strip_bound (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re ∈ Icc a b → ‖xi K s‖ ≤ C*(1+‖s‖)^2 := by
  let P := pair K
  have hint (v : ℝ) : MellinConvergent P.f_modif (v:ℂ) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin (v:ℂ)).1
  obtain ⟨M, hM, hΛ⟩ := norm_mellin_bound (hint a) (hint b)
  refine ⟨M+‖thetaConstant K‖, add_nonneg hM (norm_nonneg _), ?_⟩
  intro s hs
  have hm : ‖P.Λ₀ s‖ ≤ M := hΛ s hs
  have hp : ‖s*(s-1)‖ ≤ (1+‖s‖)^2 := by
    rw [norm_mul]
    have h := norm_sub_le s (1:ℂ)
    rw [norm_one] at h
    have h' := mul_le_mul (show ‖s‖ ≤ 1+‖s‖ by linarith)
      (show ‖s-1‖ ≤ 1+‖s‖ by linarith) (norm_nonneg _) (by positivity)
    exact h'.trans_eq (pow_two _).symm
  have hc : ‖thetaConstant K‖ ≤ (1+‖s‖)^2 * ‖thetaConstant K‖ := by
    have h := one_le_pow₀ (show (1:ℝ) ≤ 1+‖s‖ by linarith [norm_nonneg s]) (n := 2)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg (thetaConstant K))
  unfold xi
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have h := mul_le_mul hp hm (norm_nonneg _) (by positivity)
  linarith only [add_le_add h hc, show (M + ‖thetaConstant K‖)*(1+‖s‖)^2 =
    (1+‖s‖)^2*M+(1+‖s‖)^2*‖thetaConstant K‖ by ring]

end OMA.StageThreeCompletion

#print axioms OMA.StageThreeCompletion.entire
#print axioms OMA.StageThreeCompletion.reflection
#print axioms OMA.StageThreeCompletion.agrees
#print axioms OMA.StageThreeCompletion.strip_bound
