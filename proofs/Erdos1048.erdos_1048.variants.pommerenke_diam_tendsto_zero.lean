import FormalConjectures.ErdosProblems.«1048»

/-! Pommerenke's shrinking components for powers minus a constant.
This follows the principal-root argument of the previous solution (see
https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/d87b6a39089dd6553e7070e0040ff7ba282092f0
for its source and attribution; original proof in upstream PR 571).
On one component the two points share a multiplier of modulus r.
Their distance therefore reduces to that of the principal roots. -/

open Complex Metric Filter Polynomial Erdos1043

theorem OMA.solution : type_of% @Erdos1048.erdos_1048.variants.pommerenke_diam_tendsto_zero := by
  classical
  intro r hr ε hε
  have h₀ := zero_lt_one.trans hr
  have hR := ofReal_ne_zero.mpr h₀.ne'
  obtain ⟨δ, hδ, close⟩ := Metric.continuousAt_iff.mp
    (continuousAt_cpow (p := (1, 0)) one_mem_slitPlane) (ε / 3 / r) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hr)).eventually_lt_const
      (lt_min hδ zero_lt_one), (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ]
    with n hn hs hi
  intro f hf z _
  let S := connectedComponentIn (levelSet f) z
  let p (w : ℂ) := w^n / (r : ℂ)^n
  have near {w} (hw : w ∈ S) : dist (p w) 1 < min δ 1 := by
    have h : ‖w^n - (r : ℂ)^n‖ ≤ 1 := by
      simpa [levelSet, hf] using connectedComponentIn_subset _ _ hw
    rw [dist_eq_norm, show p w - 1 = (w^n-(r:ℂ)^n)/(r:ℂ)^n by simp [p, sub_div, hR],
      norm_div, norm_pow, Complex.norm_of_nonneg h₀.le]
    exact (div_le_div_of_nonneg_right h (by positivity)).trans_lt (by simpa using hs)
  have slit {w} (hw : w ∈ S) := ball_one_subset_slitPlane ((near hw).trans_le (min_le_right _ _))
  let q (w : ℂ) := p w ^ (n:ℂ)⁻¹
  have nz {w} (hw : w ∈ S) : q w ≠ 0 := cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero (slit hw)))
  let c (w : ℂ) := w / q w
  have power {w} (hw : w ∈ S) : c w ^ n = (r:ℂ)^n := by
    dsimp only [c, q]
    rw [div_pow, cpow_nat_inv_pow _ hn.ne']
    exact div_div_cancel₀ (div_ne_zero_iff.mp (slitPlane_ne_zero (slit hw))).1
  have cont : ContinuousOn c S := continuousOn_id.div
    (((continuous_id.pow n).div_const _).continuousOn.cpow_const fun _ hw => slit hw) fun _ hw => nz hw
  have small {w} (hw : w ∈ S) : dist (q w) 1 < ε / 3 / r := by
    have h : dist (p w, (n:ℂ)⁻¹) (1, 0) < δ :=
      max_lt ((near hw).trans_le (min_le_left _ _)) (by simpa using hi)
    simpa [q] using close h
  apply lt_of_le_of_lt (ediam_le_of_forall_dist_le ?_)
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith : 2*(ε/3) < ε))
  intro x hx y hy
  have same := isPreconnected_connectedComponentIn.constant_of_mapsTo
    (nthRootsFinset n ((r:ℂ)^n)).finite_toSet.isDiscrete cont
    (fun _ h => (mem_nthRootsFinset hn _).2 (power h)) hx hy
  have scale : ‖c x‖ = r := (pow_left_inj₀ (norm_nonneg _) h₀.le hn.ne').mp
    (by simpa only [norm_pow, Complex.norm_of_nonneg h₀.le] using congrArg norm (power hx))
  have diff : x-y = c x*(q x-q y) := by
    rw [mul_sub, show c x*q x = x from div_mul_cancel₀ _ (nz hx), same]
    simp [c, nz hy]
  rw [dist_eq_norm, diff, norm_mul, scale, ← dist_eq_norm]
  have h := dist_triangle_right (q x) (q y) 1
  nlinarith [mul_lt_mul_of_pos_right (lt_of_le_of_lt h (add_lt_add (small hx) (small hy))) h₀,
    div_mul_cancel₀ (ε/3) h₀.ne']
