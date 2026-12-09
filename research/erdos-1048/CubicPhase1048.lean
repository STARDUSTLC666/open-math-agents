import SymmetricCubic1048
import Quadratic1048

/-! A rational polynomial test and the exact radius interval for the
specific family X³ - r³. Every radius in that interval has minimum
counterexample degree three, without a symmetry assumption on competitors. -/

namespace CubicPhase1048
open Set Metric Polynomial SymmetricCubic1048

/-- If s = 2-r, a binomial cubic is a counterexample iff this score is nonnegative. -/
def score (r : ℝ) : ℝ := 27*(2-r)^3*(r^6-1) - (2-(2-r)^3)^3

private lemma cube_mono : StrictMono (fun t : ℝ => t^3) :=
  (show Odd 3 by decide).strictMono_pow

theorem polynomial_test {r : ℝ} (hr : 1 < r) (hr₂ : r < 2) :
    (∀ z ∈ S (r^3), ediam (connectedComponentIn (S (r^3)) z) ≤ ENNReal.ofReal (2-r)) ↔
      0 ≤ score r := by
  rw [family_criterion hr hr₂]
  let a := cubeRoot (r^3-1)
  let b := cubeRoot (r^3+1)
  let d := b-a
  let s := 2-r
  let k := a*b
  have hc : 1 < r^3 := by simpa using cube_mono hr
  have ha : a^3 = r^3-1 := cubeRoot_cube (by linarith)
  have hb : b^3 = r^3+1 := cubeRoot_cube (by linarith)
  have hk : 0 ≤ k := mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have hlen : d^3+3*k*d = 2 := by dsimp only [k,d]; nlinarith only [ha,hb]
  have mono : StrictMono (fun t : ℝ => t^3+3*k*t) := fun _ _ h =>
    add_lt_add_of_lt_of_le (cube_mono h) (mul_le_mul_of_nonneg_left h.le (by positivity))
  have hcub : (3*k*s)^3 = 27*s^3*(r^6-1) := by
    calc (3*k*s)^3 = 27*s^3*(a^3*b^3) := by dsimp only [k]; ring
         _ = _ := by rw [ha,hb]; ring
  change d ≤ s ↔ 0 ≤ 27*s^3*(r^6-1) - (2-s^3)^3
  calc d ≤ s ↔ d^3+3*k*d ≤ s^3+3*k*s := mono.le_iff_le.symm
       _ ↔ 2-s^3 ≤ 3*k*s := by rw [hlen]; constructor <;> intro h <;> linarith
       _ ↔ (2-s^3)^3 ≤ (3*k*s)^3 := cube_mono.le_iff_le.symm
       _ ↔ _ := by rw [hcub, sub_nonneg]

theorem least_of_score {r : ℝ} (hr : 1 < r) (hr₂ : r < 2) (hs : 0 ≤ score r) :
    IsLeast (Cubic1048.counterDegrees r) 3 := by
  refine ⟨⟨by decide, poly (r^3), monic_X_pow_sub_C _ (by decide), natDegree_X_pow_sub_C,
    ?_, (polynomial_test hr hr₂).mpr hs⟩, fun _ h => Quadratic1048.degree_at_least_three (by linarith) h⟩
  intro z hz
  have he := (mem_roots'.mp hz).2
  have heq : z^3 = ((r^3:ℝ):ℂ) := by simpa [poly, sub_eq_zero, IsRoot.def] using he
  have h := congrArg norm heq
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  exact (cube_mono.injective h).le

private lemma cont : Continuous score := by unfold score; fun_prop

private lemma slope (x : ℝ) :
    deriv score x = 9*(2-x)^2*(9+9*x^5*(4-3*x)-(2-(2-x)^3)^2) := by
  have id' := hasDerivAt_id' x
  have s := (id'.const_sub 2).pow 3
  have h := ((s.const_mul 27).mul ((id'.pow 6).sub_const 1)).sub ((s.const_sub 2).pow 3)
  apply HasDerivAt.deriv
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply]
  ring

private lemma increasing : StrictMonoOn score (Icc 1 (4/3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨hx₀,hx₁⟩ := hx
  have hs : 0 ≤ (2-x)^3 := pow_nonneg (by linarith) _
  have hs' : (2-x)^3 ≤ 1 := by simpa using cube_mono.monotone (show 2-x ≤ 1 by linarith)
  have hh : (2-(2-x)^3)^2 ≤ 2^2 :=
    (sq_le_sq₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hx' : 0 ≤ 9*x^5*(4-3*x) := by
    have : 0 ≤ 4-3*x := by linarith
    have : 0 ≤ x := by linarith
    positivity
  rw [slope]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith))) (by linarith)

private lemma decreasing : StrictAntiOn score (Icc (3/2) 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) cont.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨hx₀,hx₁⟩ := hx
  have h₁ : (3/2:ℝ)^5 ≤ x^5 := pow_le_pow_left₀ (by norm_num) hx₀.le _
  have h₂ : (1/2:ℝ) ≤ 3*x-4 := by linarith
  have h₃ := mul_le_mul h₁ h₂ (by norm_num : 0 ≤ (1/2:ℝ)) (by linarith : 0 ≤ x^5)
  rw [slope]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))
    (by nlinarith only [h₃, sq_nonneg (2-(2-x)^3)])

private lemma positive_middle {x : ℝ} (h₀ : 4/3 ≤ x) (h₁ : x ≤ 3/2) : 0 < score x := by
  have hh : (1/2:ℝ)^3 ≤ (2-x)^3 := cube_mono.monotone (by linarith)
  have h₆ : (4/3:ℝ)^6 ≤ x^6 := pow_le_pow_left₀ (by norm_num) h₀ _
  have h' := mul_le_mul hh (show (4/3:ℝ)^6-1 ≤ x^6-1 by linarith) (by norm_num)
    (show 0 ≤ (2-x)^3 by linarith)
  have hi : (2-(2-x)^3)^3 ≤ 2^3 := cube_mono.monotone (by linarith)
  unfold score
  linarith only [h',hi]

/-- Two and only two zeros in (1,2), each isolated to a rational interval of
width one millionth; the sign criterion includes both zeros. -/
theorem two_boundaries :
    ∃ l ∈ Ioo ((1006564:ℝ)/1000000) (1006565/1000000),
    ∃ u ∈ Ioo ((1790976:ℝ)/1000000) (1790977/1000000),
      score l = 0 ∧ score u = 0 ∧
      ∀ r ∈ Ioo (1:ℝ) 2, (score r = 0 ↔ r = l ∨ r = u) ∧ (0 ≤ score r ↔ r ∈ Icc l u) := by
  let l₀ : ℝ := 1006564/1000000
  let l₁ : ℝ := 1006565/1000000
  let u₀ : ℝ := 1790976/1000000
  let u₁ : ℝ := 1790977/1000000
  have hl₀ : score l₀ < 0 := by norm_num [score,l₀]
  have hl₁ : 0 < score l₁ := by norm_num [score,l₁]
  have hu₀ : 0 < score u₀ := by norm_num [score,u₀]
  have hu₁ : score u₁ < 0 := by norm_num [score,u₁]
  obtain ⟨l,⟨hll,hlh⟩,hl⟩ := intermediate_value_Icc (show l₀ ≤ l₁ by norm_num [l₀,l₁])
    cont.continuousOn (show (0:ℝ) ∈ Icc (score l₀) (score l₁) from ⟨hl₀.le,hl₁.le⟩)
  obtain ⟨u,⟨hul,huh⟩,hu⟩ := intermediate_value_Icc' (show u₀ ≤ u₁ by norm_num [u₀,u₁])
    cont.continuousOn (show (0:ℝ) ∈ Icc (score u₁) (score u₀) from ⟨hu₁.le,hu₀.le⟩)
  have hlo : l ∈ Ioo l₀ l₁ := ⟨lt_of_le_of_ne hll (by rintro rfl; linarith),
    lt_of_le_of_ne hlh (by rintro rfl; linarith)⟩
  have hup : u ∈ Ioo u₀ u₁ := ⟨lt_of_le_of_ne hul (by rintro rfl; linarith),
    lt_of_le_of_ne huh (by rintro rfl; linarith)⟩
  dsimp only [l₀,l₁,u₀,u₁] at hll hlh hul huh
  have ldom : l ∈ Icc 1 (4/3) := ⟨by linarith, by linarith⟩
  have udom : u ∈ Icc (3/2) 2 := ⟨by linarith, by linarith⟩
  refine ⟨l,hlo,u,hup,hl,hu,?_⟩
  rintro r ⟨hr,hr'⟩
  by_cases small : r ≤ 4/3
  · have h : r ∈ Icc 1 (4/3) := ⟨hr.le,small⟩
    have he := increasing.eq_iff_eq h ldom
    have hs := increasing.le_iff_le ldom h
    rw [hl] at he hs
    have hru : r < u := by linarith
    simp [he, hs, hru.ne, hru.le]
  by_cases large : 3/2 ≤ r
  · have h : r ∈ Icc (3/2) 2 := ⟨large,hr'.le⟩
    have he := decreasing.eq_iff_eq h udom
    have hs := decreasing.le_iff_ge udom h
    rw [hu] at he hs
    have hlr : l < r := by linarith
    simpa [he, hs, hlr.ne', hlr.le] using (eq_comm : u = r ↔ r = u)
  · have pos := positive_middle (le_of_not_ge small) (le_of_not_ge large)
    have hlr : l < r := by linarith
    have hru : r < u := by linarith
    simp [pos.ne', pos.le, hlr.ne', hru.ne, hlr.le, hru.le]

/-- Exact interval for this family, with unrestricted minimum degree on that interval. -/
theorem family_phase_and_degree :
    ∃ l ∈ Ioo ((1006564:ℝ)/1000000) (1006565/1000000),
    ∃ u ∈ Ioo ((1790976:ℝ)/1000000) (1790977/1000000),
      (∀ r ∈ Ioo (1:ℝ) 2, score r = 0 ↔ r = l ∨ r = u) ∧
      (∀ r ∈ Ioo (1:ℝ) 2,
        (∀ z ∈ S (r^3), ediam (connectedComponentIn (S (r^3)) z) ≤ ENNReal.ofReal (2-r)) ↔
          r ∈ Icc l u) ∧
      ∀ r ∈ Icc l u, IsLeast (Cubic1048.counterDegrees r) 3 := by
  obtain ⟨l,hl,u,hu,_,_,h⟩ := two_boundaries
  refine ⟨l,hl,u,hu,fun r hr => (h r hr).1,fun r hr =>
    (polynomial_test hr.1 hr.2).trans (h r hr).2,?_⟩
  rintro r ⟨hlr,hru⟩
  have hr : r ∈ Ioo (1:ℝ) 2 := ⟨by linarith [hl.1], by linarith [hu.2]⟩
  exact least_of_score hr.1 hr.2 ((h r hr).2.mpr ⟨hlr,hru⟩)

/-- An easy-to-use consequence, with entirely rational closed endpoints. -/
theorem least_on_certified_interval {r : ℝ} (hr : 1006565/1000000 ≤ r)
    (hr' : r ≤ 1790976/1000000) : IsLeast (Cubic1048.counterDegrees r) 3 := by
  obtain ⟨l,⟨_,hl⟩,u,⟨hu,_⟩,_,_,h⟩ := two_boundaries
  exact least_of_score (by linarith) (by linarith)
    (((h r ⟨by linarith,by linarith⟩).2).mpr ⟨hl.le.trans hr,hr'.trans hu.le⟩)

#print axioms polynomial_test
#print axioms two_boundaries
#print axioms least_of_score
#print axioms family_phase_and_degree
#print axioms least_on_certified_interval
end CubicPhase1048
