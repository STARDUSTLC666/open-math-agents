import DegreeBounds1048

/-! A fixed rational quartic realizes degree four for [15/8,48/25]. -/
namespace Quartic1048
open Set Metric Polynomial

noncomputable def a : ℂ := ⟨15/8,0⟩
noncomputable def b : ℂ := a*Complex.I
noncomputable def quartic : ℂ[X] := X^4 - C (a^4)
private abbrev B (v : ℂ) := ball v (1/25)

private lemma norma : ‖a‖ = 15/8 := by
  change ‖((15/8:ℝ):ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs]; norm_num

private lemma opp (x : ℂ) : dist x (-x) = 2*‖x‖ := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul]; norm_num

private lemma two_factors (z x : ℂ) :
    dist z x * dist z (-x) = ‖z^2-x^2‖ := by
  simp only [dist_eq_norm, sub_neg_eq_add, ← norm_mul]
  congr 1
  ring

private lemma small {u v p q t : ℝ} (hp : u*v < t) (h : t ≤ p*q)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (hv : q ≤ v) : u < p := by
  by_contra! h'
  exact (not_le_of_gt hp) (h.trans (mul_le_mul h' hv hq hu))

/-- Apply a scalar shrink estimate to whichever distance is the smaller. -/
private lemma split_pair {z x y : ℂ} {g t δ : ℝ} (sep : g ≤ dist x y)
    (hp : dist z x * dist z y < t)
    (shrink : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → g ≤ u+v → u*v < t → u < δ) :
    dist z x < δ ∨ dist z y < δ := by
  have hh := sep.trans (dist_triangle_left x y z)
  rcases le_total (dist z x) (dist z y) with h | h
  · exact Or.inl (shrink dist_nonneg h hh hp)
  · exact Or.inr (shrink dist_nonneg h (by linarith) (by simpa [mul_comm] using hp))

private lemma first {u v : ℝ} (hn : 0 ≤ u) (h : u ≤ v) (hs : 7 ≤ u+v) (hp : u*v < 1) :
    u < 11/75 := by
  have h₁ : u < 1 := by
    by_contra! hh
    exact (not_le_of_gt hp) (by simpa using (mul_le_mul hh (hh.trans h) (by norm_num : (0:ℝ) ≤ 1) hn))
  have h₂ : u < 1/6 := small hp (q:=6) (by norm_num) hn (by norm_num) (by linarith)
  exact small hp (q:=41/6) (by norm_num) hn (by norm_num) (by linarith)

private lemma second {u v : ℝ} (hn : 0 ≤ u) (h : u ≤ v) (hs : 15/4 ≤ u+v) (hp : u*v < 11/75) :
    u < 1/25 := by
  have h₁ : u < 1/2 := by
    by_contra! hh
    have hl := mul_le_mul hh (hh.trans h) (by norm_num : (0:ℝ) ≤ 1/2) hn
    linarith
  have h₂ : u < 1/20 := small hp (q:=13/4) (by norm_num) hn (by norm_num) (by linarith)
  exact small hp (q:=37/10) (by norm_num) hn (by norm_num) (by linarith)

theorem cover : Erdos1048.openLevelSet quartic ⊆ (B a ∪ B (-a)) ∪ (B b ∪ B (-b)) := by
  intro z hz
  have hp : ‖z^4-a^4‖ < 1 := by simpa [quartic, Erdos1048.openLevelSet] using hz
  have sep : 7 ≤ dist (a^2) (-(a^2)) := by rw [opp, norm_pow, norma]; norm_num
  have hprod : dist (z^2) (a^2) * dist (z^2) (-(a^2)) < 1 := by
    rw [two_factors, ← pow_mul, ← pow_mul]; exact hp
  have ha : 15/4 ≤ dist a (-a) := by rw [opp, norma]; norm_num
  have hb : 15/4 ≤ dist b (-b) := by rw [opp, b, norm_mul, Complex.norm_I, norma]; norm_num
  rcases split_pair sep hprod (fun hn h hs hp => first hn h hs hp) with h | h
  · left
    apply split_pair ha _ (fun hn h hs hp => second hn h hs hp)
    rw [two_factors]
    simpa only [dist_eq_norm] using h
  · right
    apply split_pair hb _ (fun hn h hs hp => second hn h hs hp)
    have heq : b^2 = -(a^2) := by simp [b, mul_pow, Complex.I_sq]
    rw [two_factors,heq]
    simpa only [dist_eq_norm] using h

private lemma separation :
    Disjoint (B a) (B (-a)) ∧ Disjoint (B b) (B (-b)) ∧
    Disjoint (B a) (B b) ∧ Disjoint (B a) (B (-b)) ∧
    Disjoint (B (-a)) (B b) ∧ Disjoint (B (-a)) (B (-b)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    norm_num [a,b,Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im]

theorem component_bound (z : ℂ) :
    ediam (connectedComponentIn (Erdos1048.openLevelSet quartic) z) ≤ ENNReal.ofReal (2/25) := by
  let K := connectedComponentIn (Erdos1048.openLevelSet quartic) z
  have pc : IsPreconnected K := isPreconnected_connectedComponentIn
  have sub : K ⊆ (B a ∪ B (-a)) ∪ (B b ∪ B (-b)) :=
    (connectedComponentIn_subset _ _).trans cover
  have diam {v : ℂ} (h : K ⊆ B v) : ediam K ≤ ENNReal.ofReal (2/25) := by
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    linarith [show dist x v < 1/25 from h hx, show dist y v < 1/25 from h hy,
      dist_triangle_right x y v]
  obtain ⟨aa,bb,ab,ab',a'b,a'b'⟩ := separation
  have dis : Disjoint (B a ∪ B (-a)) (B b ∪ B (-b)) := Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_right.mpr ⟨ab,ab'⟩,Set.disjoint_union_right.mpr ⟨a'b,a'b'⟩⟩
  rcases pc.subset_or_subset (isOpen_ball.union isOpen_ball) (isOpen_ball.union isOpen_ball) dis sub with h|h
  · exact (pc.subset_or_subset isOpen_ball isOpen_ball aa h).elim diam diam
  · exact (pc.subset_or_subset isOpen_ball isOpen_ball bb h).elim diam diam

theorem least_degree {r : ℝ} (hr : 15/8 ≤ r) (hr' : r ≤ 48/25) :
    IsLeast (Cubic1048.counterDegrees r) 4 := by
  refine ⟨⟨by decide, quartic, monic_X_pow_sub_C _ (by decide), natDegree_X_pow_sub_C,
    ?_, fun z _ => (component_bound z).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩,
    fun _ h => DegreeBounds1048.at_least_four hr (by linarith) h⟩
  intro z hz
  have e : z^4 = a^4 := by simpa [quartic, sub_eq_zero, IsRoot.def] using (mem_roots'.mp hz).2
  have ne := congrArg norm e
  simp only [norm_pow] at ne
  have same : ‖z‖ = ‖a‖ := le_antisymm
    ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 4 ≠ 0)).mp ne.le)
    ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 4 ≠ 0)).mp ne.ge)
  rw [same,norma]; exact hr

#print axioms component_bound
#print axioms least_degree
end Quartic1048
