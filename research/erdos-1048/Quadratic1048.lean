import Cubic1048

/-! In the full range 0 < r < 2, a monic linear or quadratic can never be
a counterexample to Erdős 1048. Restrict a quadratic to its line of roots:
after an isometry, its modulus there is |t²-d²|, where 2d is the distance
between the roots. The argument includes coincident roots. -/

namespace Quadratic1048
open Set Metric Polynomial

private lemma chord {s : Set ℂ} {T : ℝ → ℂ} (hT : Isometry T) {a b : ℝ} (hab : a < b)
    (h : T '' Ioo a b ⊆ s) :
    ∃ z ∈ s, ENNReal.ofReal (b-a) ≤ ediam (connectedComponentIn s z) := by
  have ht : (a+b)/2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hm := mem_image_of_mem T ht
  refine ⟨_, h hm, ?_⟩
  calc ENNReal.ofReal (b-a) = ediam (Ioo a b) := (Real.ediam_Ioo a b).symm
       _ = ediam (T '' Ioo a b) := (hT.ediam_image _).symm
       _ ≤ _ := ediam_mono ((isPreconnected_Ioo.image _ hT.continuous.continuousOn).subset_connectedComponentIn hm h)

private lemma axis (v w : ℂ) :
    ∃ (d : ℝ) (T : ℝ → ℂ), d = ‖v-w‖/2 ∧ Isometry T ∧
      ∀ t, ‖T t - v‖ * ‖T t - w‖ = |t^2-d^2| := by
  let d := ‖v-w‖/2
  obtain ⟨e, he, hd⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ v-w = (2*(d:ℂ))*e := by
    by_cases hw : v = w
    · subst w
      exact ⟨1, norm_one, by simp [d]⟩
    · have hne : ‖v-w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)
      have hz : (‖v-w‖:ℂ) ≠ 0 := by exact_mod_cast hne
      refine ⟨(v-w)/(‖v-w‖:ℂ), ?_, ?_⟩
      · simp [Complex.norm_real, hne]
      · have hh : 2*(d:ℂ) = (‖v-w‖:ℂ) := by dsimp [d]; push_cast; ring
        rw [hh]
        field_simp
  let T : ℝ → ℂ := fun t => v + ((t:ℂ) - (d:ℂ))*e
  refine ⟨d, T, rfl, isometry_iff_dist_eq.mpr ?_, ?_⟩
  · intro s t
    have sub : T s - T t = ((s-t:ℝ):ℂ)*e := by dsimp [T]; push_cast; ring
    rw [dist_eq_norm, sub, norm_mul, he, mul_one, Real.dist_eq, Complex.norm_real, Real.norm_eq_abs]
  · intro t
    have p : T t - v = ((t-d:ℝ):ℂ)*e := by dsimp [T]; push_cast; ring
    have q : T t - w = ((t+d:ℝ):ℂ)*e := by
      dsimp [T]; push_cast
      linear_combination hd
    rw [p, q, norm_mul, norm_mul, he, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
    congr 1
    ring

/-- A real chord of length strictly greater than 2-r inside one Cassini lobe. -/
private lemma quad_chord {d r : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hdr : d ≤ r) :
    ∃ a b : ℝ, a < b ∧ 2-r < b-a ∧ ∀ t ∈ Ioo a b, |t^2-d^2| < 1 := by
  by_cases small : d < 1
  · refine ⟨-1, 1, by norm_num, by linarith, ?_⟩
    rintro t ⟨ht,ht'⟩
    have td : t^2 < 1 := by nlinarith [mul_pos (show 0 < 1+t by linarith) (show 0 < 1-t by linarith)]
    have dd : d^2 < 1 := by nlinarith [mul_pos (show 0 < 1+d by linarith) (show 0 < 1-d by linarith)]
    exact abs_lt.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg d]⟩
  · have hd₁ : 1 ≤ d := le_of_not_gt small
    let a := Real.sqrt (d^2-1)
    let b := Real.sqrt (d^2+1)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have ha₂ : a^2 = d^2-1 := Real.sq_sqrt (by nlinarith [sq_nonneg (d-1)])
    have hb₂ : b^2 = d^2+1 := Real.sq_sqrt (by positivity)
    have hab : a < b := (sq_lt_sq₀ ha hb).mp (by linarith)
    have hsum : a+b < 2*d := (sq_lt_sq₀ (by positivity) (by positivity)).mp
      (by nlinarith [sq_pos_of_pos (sub_pos.mpr hab)])
    have hlen : 2-r < b-a := by
      by_contra! h
      have hmul := mul_le_mul_of_nonneg_right (show b-a ≤ 2-d by linarith) hd
      nlinarith [mul_lt_mul_of_pos_left hsum (sub_pos.mpr hab), sq_nonneg (d-1)]
    refine ⟨a,b,hab,hlen,?_⟩
    rintro t ⟨hl,hu⟩
    have h₁ := (sq_lt_sq₀ ha (ha.trans hl.le)).mpr hl
    have h₂ := (sq_lt_sq₀ (ha.trans hl.le) hb).mpr hu
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem low_degree {r : ℝ} (hr : 0 < r) {f : ℂ[X]} (hm : f.Monic)
    (hp : 0 < f.natDegree) (h₂ : f.natDegree ≤ 2) (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    ∃ z ∈ Erdos1048.openLevelSet f,
      ENNReal.ofReal (2-r) < ediam (connectedComponentIn (Erdos1048.openLevelSet f) z) := by
  have splits := IsAlgClosed.splits f
  have card := splits.natDegree_eq_card_roots
  have cases : f.roots.card = 1 ∨ f.roots.card = 2 := by omega
  rcases cases with h | h
  · obtain ⟨v,hv⟩ := Multiset.card_eq_one.mp h
    have sub : ball v 1 ⊆ Erdos1048.openLevelSet f := by
      intro z hz
      change ‖f.eval z‖ < 1
      rw [splits.eval_eq_prod_roots_of_monic hm, hv]
      simpa [dist_eq_norm] using (show dist z v < 1 from hz)
    have hcenter : v ∈ ball v 1 := mem_ball_self (by norm_num)
    have inside := (convex_ball v (1:ℝ)).isPreconnected.subset_connectedComponentIn hcenter sub
    refine ⟨_, sub hcenter, ?_⟩
    calc ENNReal.ofReal (2-r) < ENNReal.ofReal 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
         _ = ENNReal.ofReal (diam (ball v 1)) := by rw [diam_ball_eq _ (by norm_num)]; norm_num
         _ ≤ ediam (ball v 1) := ENNReal.ofReal_toReal_le
         _ ≤ _ := ediam_mono inside
  · obtain ⟨v,w,hvw⟩ := Multiset.card_eq_two.mp h
    have hv := hroots v (by simp [hvw])
    have hw := hroots w (by simp [hvw])
    obtain ⟨d,T,hd,hT,heval⟩ := axis v w
    obtain ⟨a,b,hab,len,inside⟩ := quad_chord hr (show 0 ≤ d by rw [hd]; positivity)
      (show d ≤ r by rw [hd]; linarith [norm_sub_le v w])
    have sub : T '' Ioo a b ⊆ Erdos1048.openLevelSet f := by
      rintro _ ⟨t,ht,rfl⟩
      change ‖f.eval (T t)‖ < 1
      rw [splits.eval_eq_prod_roots_of_monic hm, hvw]
      simpa [norm_mul, ← heval t] using inside t ht
    obtain ⟨z,hz,hz'⟩ := chord hT hab sub
    exact ⟨z,hz, ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hab)).2 len).trans_le hz'⟩

theorem degree_at_least_three {r : ℝ} (hr : 0 < r) {n : ℕ}
    (hn : n ∈ Cubic1048.counterDegrees r) : 3 ≤ n := by
  obtain ⟨hp,f,hm,hd,hroots,small⟩ := hn
  by_contra! h
  obtain ⟨z,hz,big⟩ := low_degree hr hm (by omega) (by omega) hroots
  exact (not_lt_of_ge (small z hz)) big

#print axioms low_degree
#print axioms degree_at_least_three
end Quadratic1048
