import FormalConjectures.ErdosProblems.«1048»

/-! Exact component diameters for the monic cubic X³ - c, c > 1.
The diameter is the length of the real interval between the two positive
solutions of x³ = c ± 1. The proof works directly on the open sublevel set. -/

namespace SymmetricCubic1048
open Set Metric Polynomial

noncomputable def poly (c : ℝ) : ℂ[X] := X ^ 3 - C (c : ℂ)
abbrev S (c : ℝ) := Erdos1048.openLevelSet (poly c)

private lemma mem_iff {c : ℝ} {z : ℂ} : z ∈ S c ↔ ‖z^3 - (c:ℂ)‖ < 1 := by
  simp [S, Erdos1048.openLevelSet, poly]

private lemma mono3 : StrictMono (fun x : ℝ => x^3) :=
  (show Odd 3 by decide).strictMono_pow

/-- Squared modulus at x + iy, as a polynomial in t = y². -/
private def H (c x t : ℝ) : ℝ := (x^2+t)^3 + (6*c*x)*t + (c^2-2*c*x^3)

private lemma value (c : ℝ) (z : ℂ) :
    ‖z^3-(c:ℂ)‖^2 = H c z.re (z.im^2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [pow_succ, pow_zero, one_mul,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, H]
  ring

private lemma Hmono {c x t u : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (htu : t ≤ u) :
    H c x t ≤ H c x u := by
  unfold H
  have h₁ : (x^2+t)^3 ≤ (x^2+u)^3 := mono3.monotone (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left htu (show 0 ≤ 6*c*x by positivity)
  linarith only [h₁, h₂]

private lemma mem_height {c : ℝ} {z : ℂ} : z ∈ S c ↔ H c z.re (z.im^2) < 1 := by
  rw [mem_iff, ← value]
  simpa only [one_pow] using
    (sq_lt_sq₀ (norm_nonneg (z^3-(c:ℂ))) (show (0:ℝ) ≤ 1 by norm_num)).symm

private lemma real_mem {c a b t : ℝ} (ha : a^3 = c-1) (hb : b^3 = c+1) :
    (t:ℂ) ∈ S c ↔ t ∈ Ioo a b := by
  rw [mem_iff, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_lt, Set.mem_Ioo]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨mono3.lt_iff_lt.mp (by linarith), mono3.lt_iff_lt.mp (by linarith)⟩
  · rintro ⟨h,k⟩
    have h' : a^3 < t^3 := mono3 h
    have k' : t^3 < b^3 := mono3 k
    constructor <;> linarith

/-- At fixed nonnegative x, moving vertically toward the real axis decreases the modulus. -/
private lemma vertical {c : ℝ} {z : ℂ} (hc : 0 ≤ c) (hx : 0 ≤ z.re) (hz : z ∈ S c)
    {s : ℝ} (hs : s^2 ≤ z.im^2) : (⟨z.re, s⟩ : ℂ) ∈ S c :=
  mem_height.mpr ((Hmono hc hx hs).trans_lt (mem_height.mp hz))

private lemma projection {c : ℝ} {z : ℂ} (hc : 0 ≤ c) (hx : 0 ≤ z.re) (hz : z ∈ S c) :
    (z.re:ℂ) ∈ S c := by
  exact vertical hc hx hz (s := 0) (by simpa using sq_nonneg z.im)

/-- The right-hand lobe fits in the disk with diameter [a,b]. On the
boundary y²=(x-a)(b-x), the exact excess over level 1 is nonnegative. -/
private lemma in_disk {c a b : ℝ} (hc : 1 < c) (ha₀ : 0 ≤ a)
    (ha : a^3 = c-1) (hb : b^3 = c+1) {z : ℂ} (hx : 0 ≤ z.re) (hz : z ∈ S c) :
    dist z (((a+b)/2:ℝ):ℂ) < (b-a)/2 := by
  obtain ⟨hal,hbr⟩ := (real_mem ha hb).mp (projection (by linarith) hx hz)
  let x := z.re
  let t := (x-a)*(b-x)
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hal.le) (sub_nonneg.mpr hbr.le)
  have hab : a < b := hal.trans hbr
  have edge : H c x t - 1 = 3*(a+b)*(b-a)^2*x*t := by
    have hc' : c = (a^3+b^3)/2 := by linarith
    have hd : (1:ℝ) = ((b^3-a^3)/2)^2 := by rw [ha, hb]; ring
    unfold H
    rw [hc', hd]
    dsimp [t]
    ring
  have nonneg : 0 ≤ 3*(a+b)*(b-a)^2*x*t := by
    have hb₀ := ha₀.trans hab.le
    exact mul_nonneg (mul_nonneg (by positivity) hx) ht
  have hy : z.im^2 < t := by
    by_contra! h
    have h' := Hmono (by linarith : 0 ≤ c) hx h
    have h'' := mem_height.mp hz
    change H c x (z.im^2) < 1 at h''
    linarith
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) (by linarith)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  dsimp [t, x] at hy
  nlinarith only [hy]

private lemma off_axis {c : ℝ} (hc : 1 < c) {z : ℂ} (hz : z ∈ S c) : z.re ≠ 0 := by
  intro zero
  have h := mem_height.mp hz
  simp only [zero, H, zero_pow (by decide : 2 ≠ 0), zero_add, mul_zero, zero_mul,
    add_zero, zero_pow (by decide : 3 ≠ 0), sub_zero] at h
  have hh : 1 < c^2 := by nlinarith [sq_nonneg (c-1)]
  nlinarith only [h, hh, show 0 ≤ (z.im^2)^3 by positivity]

private lemma right_formula {c a b : ℝ} (hc : 1 < c) (ha₀ : 0 ≤ a)
    (ha : a^3 = c-1) (hb : b^3 = c+1) {z : ℂ} (hx : 0 < z.re) (hz : z ∈ S c) :
    ediam (connectedComponentIn (S c) z) = ENNReal.ofReal (b-a) := by
  let K := connectedComponentIn (S c) z
  have hk : IsPreconnected K := isPreconnected_connectedComponentIn
  have sub : K ⊆ S c := connectedComponentIn_subset _ _
  have hzK : z ∈ K := mem_connectedComponentIn hz
  have sign : K ⊆ {w : ℂ | 0 < w.re} := by
    have cover : K ⊆ {w : ℂ | 0 < w.re} ∪ {w : ℂ | w.re < 0} :=
      fun w hw => (lt_or_gt_of_ne (off_axis hc (sub hw))).symm
    have dis : Disjoint {w : ℂ | 0 < w.re} {w : ℂ | w.re < 0} :=
      Set.disjoint_left.mpr (fun w (h : 0 < w.re) (k : w.re < 0) => (not_lt_of_ge h.le) k)
    rcases hk.subset_or_subset (isOpen_lt continuous_const Complex.continuous_re)
        (isOpen_lt Complex.continuous_re continuous_const) dis cover with hs | hs
    · exact hs
    · exact ((not_lt_of_ge hx.le) (hs hzK)).elim
  apply le_antisymm
  · apply ediam_le_of_forall_dist_le
    intro p hp q hq
    have h₁ := in_disk hc ha₀ ha hb (sign hp).le (sub hp)
    have h₂ := in_disk hc ha₀ ha hb (sign hq).le (sub hq)
    linarith [dist_triangle_right p q (((a+b)/2:ℝ):ℂ)]
  · let path : ℝ → ℂ := fun u => ⟨z.re, u*z.im⟩
    have cp : Continuous path := by simp only [path, Complex.mk_eq_add_mul_I]; fun_prop
    have pin : path '' Icc 0 1 ⊆ S c := by
      rintro _ ⟨u, ⟨hu,hu'⟩, rfl⟩
      apply vertical (by linarith) hx.le hz
      rw [mul_pow]
      simpa using (mul_le_mul_of_nonneg_right (show u^2 ≤ 1 by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]) (sq_nonneg z.im))
    have hpz : z ∈ path '' Icc 0 1 := ⟨1, by constructor <;> norm_num, by simp [path]⟩
    have hp0 : (z.re:ℂ) ∈ path '' Icc 0 1 := ⟨0, by constructor <;> norm_num, by simp [path]; rfl⟩
    have projK := ((isPreconnected_Icc.image path cp.continuousOn).subset_connectedComponentIn hpz pin) hp0
    have realSub : ((↑) : ℝ → ℂ) '' Ioo a b ⊆ S c := by
      rintro _ ⟨t, ht, rfl⟩
      exact (real_mem ha hb).mpr ht
    have memI := (real_mem ha hb).mp (projection (by linarith) hx.le hz)
    have sK := (isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem ((↑) : ℝ → ℂ) memI) realSub
    rw [connectedComponentIn_eq projK]
    calc ENNReal.ofReal (b-a) = ediam (Ioo a b) := (Real.ediam_Ioo _ _).symm
         _ = ediam (((↑) : ℝ → ℂ) '' Ioo a b) := (Complex.isometry_ofReal.ediam_image _).symm
         _ ≤ _ := ediam_mono sK

/-- At least one of the three rotations has nonnegative real part. -/
private lemma rotate (z : ℂ) : ∃ u : ℂ, u^3 = 1 ∧ 0 ≤ (u*z).re := by
  let w : ℂ := ⟨-1/2, Real.sqrt 3/2⟩
  have hw : w^2+w+1 = 0 := by
    apply Complex.ext <;>
      norm_num [w, pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;>
      nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]
  have hw₃ : w^3 = 1 := by linear_combination (w-1)*hw
  have hsum : z+w*z+w^2*z = 0 := by linear_combination z*hw
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.zero_re] at hre
  by_cases hz : 0 ≤ z.re
  · exact ⟨1, by norm_num, by simpa⟩
  by_cases h₁ : 0 ≤ (w*z).re
  · exact ⟨w,hw₃,h₁⟩
  · exact ⟨w^2, by rw [← pow_mul, Nat.mul_comm, pow_mul, hw₃, one_pow], by linarith⟩

/-- All components, including the rotated ones, have the same exact diameter. -/
theorem diameter_of_endpoints {c a b : ℝ} (hc : 1 < c) (ha₀ : 0 ≤ a)
    (ha : a^3 = c-1) (hb : b^3 = c+1) {z : ℂ} (hz : z ∈ S c) :
    ediam (connectedComponentIn (S c) z) = ENNReal.ofReal (b-a) := by
  obtain ⟨u,hu,hx⟩ := rotate z
  have hnorm : ‖u‖ = 1 := mono3.injective (by simpa [norm_pow] using congrArg norm hu)
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  let e := Homeomorph.mulLeft₀ u hn
  have iso : Isometry e := isometry_iff_dist_eq.mpr (by
    intro p q
    change dist (u*p) (u*q) = dist p q
    simp [dist_eq_norm, ← mul_sub, hnorm])
  have pres (y : ℂ) : e y ∈ S c ↔ y ∈ S c := by
    change u*y ∈ S c ↔ y ∈ S c
    simp only [mem_iff, mul_pow, hu, one_mul]
  have img : e '' S c = S c := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact (pres y).mpr hy
    · intro y hy
      obtain ⟨v,rfl⟩ := e.surjective y
      exact ⟨v, (pres v).mp hy, rfl⟩
  have hz' := (pres z).mpr hz
  rw [← iso.ediam_image, e.image_connectedComponentIn hz, img]
  exact right_formula hc ha₀ ha hb (lt_of_le_of_ne hx (off_axis hc hz').symm) hz'

noncomputable def cubeRoot (x : ℝ) : ℝ := x ^ ((3:ℝ)⁻¹)

theorem cubeRoot_cube {x : ℝ} (hx : 0 ≤ x) : (cubeRoot x)^3 = x :=
  Real.rpow_inv_natCast_pow hx (by decide : (3:ℕ) ≠ 0)

theorem exact_diameter {c : ℝ} (hc : 1 < c) {z : ℂ} (hz : z ∈ S c) :
    ediam (connectedComponentIn (S c) z) =
      ENNReal.ofReal (cubeRoot (c+1) - cubeRoot (c-1)) :=
  diameter_of_endpoints hc (Real.rpow_nonneg (by linarith) _)
    (cubeRoot_cube (by linarith)) (cubeRoot_cube (by linarith)) hz

/-- For this family the diameter test is necessary as well as sufficient. -/
theorem family_criterion {r : ℝ} (hr : 1 < r) (hr₂ : r < 2) :
    (∀ z ∈ S (r^3), ediam (connectedComponentIn (S (r^3)) z) ≤ ENNReal.ofReal (2-r)) ↔
      cubeRoot (r^3+1) - cubeRoot (r^3-1) ≤ 2-r := by
  have hc : 1 < r^3 := by simpa using mono3 hr
  have inside : (r:ℂ) ∈ S (r^3) := by simp [mem_iff]
  constructor
  · intro h
    have p := h _ inside
    rw [exact_diameter hc inside, ENNReal.ofReal_le_ofReal_iff (by linarith)] at p
    exact p
  · intro h z hz
    exact (exact_diameter hc hz).le.trans (ENNReal.ofReal_le_ofReal h)

#print axioms exact_diameter
#print axioms family_criterion
end SymmetricCubic1048
