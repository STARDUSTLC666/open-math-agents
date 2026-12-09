import FormalConjectures.ErdosProblems.«1048»

/-!
# A rational-coordinate cubic counterexample for Erdős 1048

At r = 3/2, three roots separated by at least 5/2 force the open sublevel
set of their monic product into three disjoint open disks of radius 1/5.
Hence no component can have diameter strictly larger than 2-r = 1/2.
The same example has minimum possible degree for every r in [3/2, 8/5].
-/

namespace Cubic1048
open Set Metric Polynomial

noncomputable def a : ℂ := ⟨3/2, 0⟩
noncomputable def b : ℂ := ⟨-3/4, 5/4⟩
noncomputable def c : ℂ := ⟨-3/4, -5/4⟩

noncomputable def cubic : ℂ[X] := (X - C a) * (X - C b) * (X - C c)

/-- The witness even has rational coefficients. -/
theorem cubic_expanded : cubic = X ^ 3 - C (1/8) * X - C (51/16) := by
  apply Polynomial.funext
  intro z
  simp only [cubic, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  apply Complex.ext <;>
    norm_num [a, b, c, pow_succ, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

private lemma radii : ‖a‖ ≤ 3/2 ∧ ‖b‖ ≤ 3/2 ∧ ‖c‖ ≤ 3/2 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    norm_num [Complex.sq_norm, Complex.normSq_apply, a, b, c]

private lemma separation : 5/2 ≤ dist a b ∧ 5/2 ≤ dist a c ∧ 5/2 ≤ dist b c := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [dist_eq_norm]
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, a, b, c]

/-- Iterate the triangle inequality. When u < 1, each other factor is
at least 3/2. The product bound forces u < 1/2, and then the other two
factors are at least 2. Once u < 1/4, they both exceed 9/4. -/
private lemma shrink {u v w : ℝ} (h : u < 1)
    (hv : 5/2 ≤ u+v) (hw : 5/2 ≤ u+w) (hp : u*v*w < 1) : u < 1/5 := by
  by_cases neg : u < 0
  · linarith
  have huv : 0 ≤ u*v := mul_nonneg (le_of_not_gt neg) (by linarith)
  have half : u < 1/2 := by
    by_contra! hu
    have low : (1/2 : ℝ) * (3/2) * (3/2) ≤ u*v*w := by gcongr <;> linarith
    linarith
  have quarter : u < 1/4 := by
    by_contra! hu
    have low : (1/4 : ℝ) * 2 * 2 ≤ u*v*w := by gcongr <;> linarith
    linarith
  by_contra! hu
  have low : (1/5 : ℝ) * (9/4) * (9/4) ≤ u*v*w := by gcongr <;> linarith
  linarith

theorem cover : Erdos1048.openLevelSet cubic ⊆
    ball a (1/5) ∪ (ball b (1/5) ∪ ball c (1/5)) := by
  intro z hz
  have hp : dist z a * dist z b * dist z c < 1 := by
    simpa [Erdos1048.openLevelSet, cubic, dist_eq_norm, norm_mul] using hz
  obtain ⟨ab, ac, bc⟩ := separation
  have hab := ab.trans (dist_triangle_left a b z)
  have hac := ac.trans (dist_triangle_left a c z)
  have hbc := bc.trans (dist_triangle_left b c z)
  have near : dist z a < 1 ∨ dist z b < 1 ∨ dist z c < 1 := by
    by_contra! hall
    obtain ⟨ha,hb,hc⟩ := hall
    have low : (1:ℝ)*1*1 ≤ dist z a * dist z b * dist z c := by gcongr
    linarith
  change dist z a < 1/5 ∨ dist z b < 1/5 ∨ dist z c < 1/5
  rcases near with h | h | h
  · exact Or.inl (shrink h hab hac hp)
  · right; left
    exact shrink (v := dist z a) (w := dist z c) h (by linarith) hbc
      (by simpa [mul_comm, mul_left_comm, mul_assoc] using hp)
  · right; right
    exact shrink (v := dist z a) (w := dist z b) h (by linarith) (by linarith)
      (by simpa [mul_comm, mul_left_comm, mul_assoc] using hp)

theorem component_diameter (z : ℂ) :
    ediam (connectedComponentIn (Erdos1048.openLevelSet cubic) z) ≤ ENNReal.ofReal (2/5) := by
  let K := connectedComponentIn (Erdos1048.openLevelSet cubic) z
  have pc : IsPreconnected K := isPreconnected_connectedComponentIn
  have sub : K ⊆ ball a (1/5) ∪ (ball b (1/5) ∪ ball c (1/5)) :=
    (connectedComponentIn_subset _ _).trans cover
  obtain ⟨ab, ac, bc⟩ := separation
  have sep {x y : ℂ} (h : 5/2 ≤ dist x y) : Disjoint (ball x (1/5)) (ball y (1/5)) :=
    ball_disjoint_ball (by linarith)
  have small {v : ℂ} (h : K ⊆ ball v (1/5)) : ediam K ≤ ENNReal.ofReal (2/5) := by
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    have hx' : dist x v < 1/5 := h hx
    have hy' : dist y v < 1/5 := h hy
    linarith [dist_triangle_right x y v]
  have dis : Disjoint (ball a (1/5)) (ball b (1/5) ∪ ball c (1/5)) :=
    Set.disjoint_union_right.mpr ⟨sep ab, sep ac⟩
  rcases pc.subset_or_subset isOpen_ball (isOpen_ball.union isOpen_ball) dis sub with h | h
  · exact small h
  · rcases pc.subset_or_subset isOpen_ball isOpen_ball (sep bc) h with h | h
    · exact small h
    · exact small h

theorem cubic_spec : cubic.Monic ∧ cubic.degree = 3 ∧ ∀ z ∈ cubic.roots, ‖z‖ ≤ 3/2 := by
  refine ⟨((monic_X_sub_C a).mul (monic_X_sub_C b)).mul (monic_X_sub_C c), ?_, ?_⟩
  · norm_num [cubic, degree_mul, degree_X_sub_C]
  · intro z hz
    have zero : cubic.eval z = 0 := (mem_roots'.mp hz).2
    simp only [cubic, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at zero
    rcases zero with (rfl | rfl) | rfl
    · exact radii.1
    · exact radii.2.1
    · exact radii.2.2

theorem counterexample : type_of% @Erdos1048.erdos_1048 := by
  intro universal
  obtain ⟨hm, hd, hr⟩ := cubic_spec
  obtain ⟨z, _, h⟩ := universal (3/2) cubic (by norm_num) (by norm_num) hm
    (by rw [hd]; decide) hr
  rw [show (2:ℝ) - 3/2 = 1/2 by norm_num] at h
  exact (not_lt_of_ge ((component_diameter z).trans (ENNReal.ofReal_le_ofReal (by norm_num)))) h

/-- A root of a monic linear or quadratic has a whole radius-4/15 disk in
the sublevel set whenever all roots have norm at most 8/5. This works with
repeated roots as well. -/
theorem low_degree_has_large_component {f : ℂ[X]} (hm : f.Monic)
    (hpos : 1 ≤ f.natDegree) (hdeg : f.natDegree ≤ 2)
    (hr : ∀ z ∈ f.roots, ‖z‖ ≤ 8/5) :
    ∃ v ∈ Erdos1048.openLevelSet f,
      ENNReal.ofReal (1/2) < ediam (connectedComponentIn (Erdos1048.openLevelSet f) v) := by
  have hs := IsAlgClosed.splits f
  have hd := hs.natDegree_eq_card_roots
  obtain ⟨v, hB⟩ : ∃ v : ℂ, ball v (4/15) ⊆ Erdos1048.openLevelSet f := by
    have cases : f.roots.card = 1 ∨ f.roots.card = 2 := by omega
    rcases cases with one | two
    · obtain ⟨v, hv⟩ := Multiset.card_eq_one.mp one
      refine ⟨v, ?_⟩
      intro z hz
      have h : dist z v < 4/15 := hz
      change ‖f.eval z‖ < 1
      rw [hs.eval_eq_prod_roots_of_monic hm, hv]
      simpa [dist_eq_norm] using (lt_trans h (by norm_num : (4/15 : ℝ) < 1))
    · obtain ⟨v, w, hvw⟩ := Multiset.card_eq_two.mp two
      have hv := hr v (by simp [hvw])
      have hw := hr w (by simp [hvw])
      have hsep : dist v w ≤ 16/5 := by rw [dist_eq_norm]; linarith [norm_sub_le v w]
      refine ⟨v, ?_⟩
      intro z hz
      have h : dist z v < 4/15 := hz
      change ‖f.eval z‖ < 1
      rw [hs.eval_eq_prod_roots_of_monic hm, hvw]
      calc ‖((({v, w} : Multiset ℂ).map (z - ·)).prod)‖ = dist z v * dist z w := by
             simp [dist_eq_norm]
           _ ≤ 4/15 * (52/15) := mul_le_mul h.le (by linarith [dist_triangle z v w]) dist_nonneg (by norm_num)
           _ < 1 := by norm_num
  have hcenter : v ∈ ball v (4/15) := mem_ball_self (by norm_num)
  refine ⟨v, hB hcenter, ?_⟩
  have hball := (convex_ball v (4/15)).isPreconnected.subset_connectedComponentIn hcenter hB
  calc ENNReal.ofReal (1/2) < ENNReal.ofReal (8/15) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
       _ = ENNReal.ofReal (diam (ball v (4/15))) := by rw [diam_ball_eq _ (by norm_num)]; norm_num
       _ ≤ ediam (ball v (4/15)) := ENNReal.ofReal_toReal_le
       _ ≤ _ := ediam_mono hball

/-- Positive degrees of monic counterexamples at a prescribed root radius. -/
def counterDegrees (r : ℝ) : Set ℕ :=
  {n | 0 < n ∧ ∃ f : ℂ[X], f.Monic ∧ f.natDegree = n ∧
    (∀ z ∈ f.roots, ‖z‖ ≤ r) ∧ ∀ z ∈ Erdos1048.openLevelSet f,
      ediam (connectedComponentIn (Erdos1048.openLevelSet f) z) ≤ ENNReal.ofReal (2 - r)}

/-- The SAME rational-coordinate cubic witnesses sharp degree throughout the interval. -/
theorem least_degree {r : ℝ} (hr₀ : 3/2 ≤ r) (hr₁ : r ≤ 8/5) :
    IsLeast (counterDegrees r) 3 := by
  constructor
  · refine ⟨by decide, cubic, cubic_spec.1, natDegree_eq_of_degree_eq_some cubic_spec.2.1,
      fun z hz => (cubic_spec.2.2 z hz).trans hr₀, fun z _ => ?_⟩
    exact (component_diameter z).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · rintro n ⟨hpos, f, hm, deg, hr, small⟩
    by_contra! hn
    obtain ⟨z, hz, large⟩ := low_degree_has_large_component hm (by omega) (by omega)
      (fun a ha => (hr a ha).trans hr₁)
    exact (not_lt_of_ge ((small z hz).trans (ENNReal.ofReal_le_ofReal (by linarith)))) large

#print axioms counterexample
#print axioms cubic_expanded
#print axioms low_degree_has_large_component
#print axioms least_degree
end Cubic1048
