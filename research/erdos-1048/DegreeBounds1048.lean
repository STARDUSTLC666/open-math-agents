import Cubic1048

/-! A uniform root-disk obstruction, valid in every positive degree. -/

namespace DegreeBounds1048
open Set Metric Polynomial

private lemma prod_bound (s : Multiset ℂ) {z : ℂ} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ a ∈ s, ‖z-a‖ ≤ M) : ‖(s.map (z - ·)).prod‖ ≤ M^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    rw [mul_comm ‖z-a‖]
    exact mul_le_mul (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)))
      (h a (Multiset.mem_cons_self _ _)) (norm_nonneg _) (pow_nonneg hm _)

/-- A ball about any chosen root is contained in the open sublevel set. Root
multiplicities are retained in the remaining multiset of factors. -/
theorem root_disk {f : ℂ[X]} (hm : f.Monic) {v : ℂ} (hv : v ∈ f.roots)
    {r δ M : ℝ} (hr : ∀ z ∈ f.roots, ‖z‖ ≤ r) (hM : 0 < M) (cap : δ+2*r ≤ M)
    (mass : δ*M^(f.natDegree-1) ≤ 1) : ball v δ ⊆ Erdos1048.openLevelSet f := by
  have splits := IsAlgClosed.splits f
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hv
  have card := splits.natDegree_eq_card_roots
  rw [hs,Multiset.card_cons] at card
  intro z hz
  have near : ‖z-v‖ < δ := by simpa [dist_eq_norm] using (show dist z v < δ from hz)
  have far (w : ℂ) (hw : w ∈ s) : ‖z-w‖ ≤ M := by
    have root : w ∈ f.roots := by rw [hs]; exact Multiset.mem_cons_of_mem hw
    have sep := norm_sub_le v w
    have tri := dist_triangle z v w
    simp only [dist_eq_norm] at tri
    linarith [hr v hv, hr w root]
  change ‖f.eval z‖ < 1
  rw [splits.eval_eq_prod_roots_of_monic hm, hs, Multiset.map_cons, Multiset.prod_cons, norm_mul]
  have hc : s.card = f.natDegree-1 := by omega
  calc ‖z-v‖ * ‖(s.map (z - ·)).prod‖ ≤ ‖z-v‖ * M^s.card :=
         mul_le_mul_of_nonneg_left (prod_bound _ hM.le far) (norm_nonneg _)
       _ < δ*M^s.card := mul_lt_mul_of_pos_right near (pow_pos hM _)
       _ ≤ 1 := by rwa [hc]

/-- Necessary scalar inequality for any counterexample of degree n. -/
theorem necessary {r : ℝ} {n : ℕ} (hn : n ∈ Cubic1048.counterDegrees r) {δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 < M) (cap : δ+2*r ≤ M) (mass : δ*M^(n-1) ≤ 1) :
    2*δ ≤ 2-r := by
  obtain ⟨hp,f,hm,hd,hr,small⟩ := hn
  have card := (IsAlgClosed.splits f).natDegree_eq_card_roots
  obtain ⟨v,hv⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < f.roots.card by omega)
  have sub := root_disk hm hv hr hM cap (by simpa [hd] using mass)
  have center : v ∈ ball v δ := mem_ball_self hδ
  have low : ENNReal.ofReal (2*δ) ≤ ediam (connectedComponentIn (Erdos1048.openLevelSet f) v) := by
    calc ENNReal.ofReal (2*δ) = ENNReal.ofReal (diam (ball v δ)) := by rw [diam_ball_eq _ hδ.le]
         _ ≤ ediam (ball v δ) := ENNReal.ofReal_toReal_le
         _ ≤ _ := ediam_mono ((convex_ball v δ).isPreconnected.subset_connectedComponentIn center sub)
  exact (ENNReal.ofReal_le_ofReal_iff'.mp (low.trans (small v (sub center)))).resolve_right
    (not_le_of_gt (by positivity))

/-- In particular no bounded degree suffices as the allowed radius approaches 2. -/
theorem near_two {r : ℝ} (hr : r < 2) {n : ℕ} (hn : n ∈ Cubic1048.counterDegrees r) :
    2 / (5:ℝ)^(n-1) ≤ 2-r := by
  have hh : (1:ℝ) ≤ 5^(n-1) := one_le_pow₀ (by norm_num)
  have hp : (0:ℝ) < 5^(n-1) := by positivity
  have hδ : (1:ℝ)/5^(n-1) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have h := necessary hn (δ := 1 / (5:ℝ)^(n-1)) (M := 5) (by positivity) (by norm_num)
    (by linarith) (by field_simp; norm_num)
  simpa only [div_eq_mul_inv, one_mul] using h

/-- No polynomial of degree at most three can work anywhere from 15/8 up to 2. -/
theorem at_least_four {r : ℝ} (hr : 15/8 ≤ r) (hr₂ : r < 2) {n : ℕ}
    (hn : n ∈ Cubic1048.counterDegrees r) : 4 ≤ n := by
  by_contra! h
  have e : n-1 ≤ 2 := by omega
  by_cases low : r ≤ 48/25
  · have hm := pow_le_pow_right₀ (show (1:ℝ) ≤ 391/100 by norm_num) e
    have hh := necessary hn (δ := 63/1000) (M := 391/100) (by norm_num) (by norm_num)
      (by linarith) (by linarith only [hm])
    linarith
  · have hm := pow_le_pow_right₀ (show (1:ℝ) ≤ 41/10 by norm_num) e
    have hh := necessary hn (δ := 1/20) (M := 41/10) (by norm_num) (by norm_num)
      (by linarith) (by linarith only [hm])
    linarith

#print axioms near_two
#print axioms at_least_four
end DegreeBounds1048
