import StageThreeQuadraticAnalytic
import StageThreeRationalBoxes
import StageThreeRatioBoxes

/-! Exact Taylor jets and outward intervals for the finite periodic approximation. -/
noncomputable section
namespace OMA.StageThreeQuadraticBoxes
open Complex Finset NumberField StageThreeTaylor StageThreeFiniteTaylor
open StageThreePeriodic StageThreeRationalAnalytic StageThreeQuadraticAnalytic
open StageThreeSeriesBoxes StageThreeApproximationBoxes StageThreeCayleyBoxes StageThreeRationalBoxes
open StageThreeFixed (Box integer)
open scoped PowerSeries

local notation "PS" => ℂ⟦X⟧
local notation "ℭ" => PowerSeries.C

private def first (q r : ℕ) : ℕ := if r = 0 then q else r

private theorem first_pos {q : ℕ} [NeZero q] (r : ℕ) : 0 < first q r := by
  unfold first
  split_ifs <;> have := NeZero.pos q <;> omega

private theorem start_eq {q : ℕ} [NeZero q] (r : ℕ) (hr : r < q) :
    start (r : ZMod q) = (first q r : ℝ) / q := by
  have hval := ZMod.val_natCast_of_lt hr
  by_cases h : r = 0
  · subst r
    simp [start, first, NeZero.ne q]
  · have hne : (r : ZMod q) ≠ 0 := by
      intro hz
      rw [hz, ZMod.val_zero] at hval
      exact h hval.symm
    simp [start, first, hne, h, hval]

private theorem sum_zmod_range {A : Type*} [AddCommMonoid A] {q : ℕ} [NeZero q]
    (f : ZMod q → A) : (∑ r, f r) = ∑ r ∈ range q, f (r : ZMod q) := by
  let e : ZMod q ≃ Fin q := {
    toFun r := ⟨r.val, ZMod.val_lt r⟩
    invFun r := (r.val : ZMod q)
    left_inv := ZMod.natCast_zmod_val
    right_inv := fun r => Fin.ext (ZMod.val_natCast_of_lt r.isLt) }
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e _ _ (fun r => by simp [e])

private theorem power_shifted (q : ℕ) [NeZero q] :
    jet 2 (fun s : ℂ => (q:ℂ)^(-s)) = powerJet q 2 := by
  have hn : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have he (h : ℂ) : (q:ℂ)^(-(2+h)) =
      ((q:ℂ)^2)⁻¹ * Complex.exp ((-(Real.log q:ℂ))*h) := by
    rw [neg_add, Complex.cpow_add _ _ hn, Complex.cpow_neg,
      show (2:ℂ) = ((2:ℕ):ℂ) by norm_num, Complex.cpow_natCast,
      Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_natCast q, ← Complex.ofReal_log (by positivity)]
    congr 2
    ring
  rw [← StageThreeTaylor.shift]
  simp_rw [he]
  rw [StageThreeTaylor.mul (f := fun _ => ((q:ℂ)^2)⁻¹)
    (g := fun h => Complex.exp ((-(Real.log q:ℂ))*h)) analyticAt_const (by fun_prop),
    StageThreeTaylor.constant, StageThreeTaylor.expLinear]
  simp only [powerJet, Complex.ofReal_natCast]

private def periodicJet (q N : ℕ) (v : ℕ → ℤ) : PS :=
  powerJet q 2 *
    (∑ r ∈ range q, ℭ (v r : ℂ) * approximationJet ((first q r : ℝ)/q) N)

private theorem periodic_jet {q : ℕ} [NeZero q] (N : ℕ)
    (v : ℕ → ℤ) (χ : ZMod q → ℂ) (hv : ∀ r < q, χ (r : ZMod q) = v r) :
    jet 2 (approximationPeriodic χ N) = periodicJet q N v := by
  have hF : approximationPeriodic χ N = fun s : ℂ =>
      (q:ℂ)^(-s) * ∑ r ∈ range q, (v r : ℂ) * approximation ((first q r : ℝ)/q) N s := by
    funext s
    unfold approximationPeriodic
    rw [sum_zmod_range]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    rw [start_eq _ (mem_range.mp hr), hv r (mem_range.mp hr)]
  have hn : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hp : AnalyticAt ℂ (fun s : ℂ => (q:ℂ)^(-s)) 2 := by
    simp_rw [Complex.cpow_def_of_ne_zero hn]
    fun_prop
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have ha (r : ℕ) : AnalyticAt ℂ (approximation ((first q r : ℝ)/q) N) 2 :=
    approximation_analytic (div_pos (Nat.cast_pos.mpr (first_pos r)) hq) N (by norm_num)
  have hterm (r : ℕ) : AnalyticAt ℂ
      (fun s => (v r : ℂ) * approximation ((first q r : ℝ)/q) N s) 2 :=
    analyticAt_const.mul (ha r)
  rw [hF, StageThreeTaylor.mul hp (Finset.analyticAt_fun_sum _ fun r _ => hterm r),
    power_shifted, StageThreeTaylor.sum, periodicJet]
  · congr 1
    apply sum_congr rfl
    intro r _
    rw [StageThreeTaylor.mul (f := fun _ => (v r:ℂ)) analyticAt_const (ha r),
      StageThreeTaylor.constant, jet_approximation
      (div_pos (Nat.cast_pos.mpr (first_pos r)) hq)]
  · exact fun r _ => hterm r

def periodicBox (q N : ℕ) (v : ℕ → ℤ) : BSeries :=
  times (powerBox q 1 2) (sums (fun r => scaleBy (integer (v r)) (approximationBox (first q r) q N)) q)

theorem periodicBox_sound {q : ℕ} [NeZero q] (N : ℕ) (v : ℕ → ℤ)
    (χ : ZMod q → ℂ) (hv : ∀ r < q, χ (r : ZMod q) = v r) :
    Sound (periodicBox q N v) (jet 2 (approximationPeriodic χ N)) := by
  rw [periodic_jet N v χ hv]
  unfold periodicBox periodicJet
  apply times_sound
  · simpa using powerBox_sound (a := q) (b := 1) (NeZero.pos q) (by decide) 2
  · apply sums_sound
    exact fun r _ => scaleBy_sound (enc_integer _) (approximationBox_sound (first_pos r) (NeZero.pos q) N)

/- The inner sum can be replayed once per coefficient and reused in every convolution. -/

def periodicSumWith (logs : ℕ → Box) (q N : ℕ) (v : ℕ → ℤ) : BSeries :=
  sums (fun r => if v r = 0 then constant (integer 0)
    else scaleBy (integer (v r)) (StageThreeRatioBoxes.approximationBoxWith logs (first q r) q N)) q

def periodicBoxWith (logs : ℕ → Box) (q N : ℕ) (v : ℕ → ℤ) : BSeries :=
  times (StageThreeRatioBoxes.coeffBox (logs q) q 1 2) (periodicSumWith logs q N v)

theorem periodicBoxWith_sound {q : ℕ} [NeZero q] (N : ℕ) (v : ℕ → ℤ)
    (χ : ZMod q → ℂ) (hv : ∀ r < q, χ (r : ZMod q) = v r)
    {logs : ℕ → Box}
    (hl : ∀ m, 0 < m → m ≤ (N+1)*q → StageThreeFixed.Contains (logs m) (Real.log m)) :
    Sound (periodicBoxWith logs q N v) (jet 2 (approximationPeriodic χ N)) := by
  rw [periodic_jet N v χ hv]
  unfold periodicBoxWith periodicJet
  apply times_sound
  · have hq : q ≤ (N+1)*q := by nlinarith
    simpa using StageThreeRatioBoxes.coeffBox_sound (a := q) (b := 1)
      (NeZero.pos q) (by decide) (by simpa using hl q (NeZero.pos q) hq) 2
  · unfold periodicSumWith
    apply sums_sound
    intro r hr
    split_ifs with h
    · simpa only [h, Int.cast_zero, map_zero, zero_mul] using constant_sound (enc_integer 0)
    · apply scaleBy_sound (enc_integer _)
      apply StageThreeRatioBoxes.approximationBoxWith_sound (first_pos r) (NeZero.pos q) N
      intro m hm hb
      refine hl m hm (hb.trans (max_le ?_ ?_))
      · nlinarith
      · have hfirst : first q r ≤ q := by unfold first; split_ifs <;> omega
        rw [Nat.add_mul, one_mul]
        omega

/-- The same root-exclusion fit can use any checked enclosure of the finite approximant's jet. -/
theorem fit_of_near {q : ℕ} [NeZero q] (χ : ZMod q → ℂ) (hχ : ∀ r, ‖χ r‖ ≤ 1)
    (K : Type) [Field K] [NumberField K] (hk : Module.finrank ℚ K = 2)
    (hc : StageTwoQuadraticFactor.Counts K χ) (i : Fin 68) {a : BSeries}
    (ha : Sound a (jet 0 (quadraticApprox χ)))
    (hnear : ∀ j < 27, Near (scaledBox a j) ((StageTwoKernel.centers
      (StageThreeInverseChecks.rowAt i.val))[j]?.getD 0)) :
    StageThreeBudget.FitsCoarse (StageThreeInverseChecks.rowAt i.val) K := by
  intro j hj
  have hlen : (StageTwoKernel.centers (StageThreeInverseChecks.rowAt i.val)).length = 27 := by
    rw [StageTwoKernel.centers, List.length_map]
    exact (StageThreeInverseChecks.checked i).2.1
  have hj' := hlen ▸ hj
  let c := ((StageTwoKernel.centers (StageThreeInverseChecks.rowAt i.val))[j] : ℂ) / 2^33
  let z := (((3/4:ℝ)^j:ℝ):ℂ) * StageThreeCauchy.coeff (quadraticApprox χ) 0 j
  have h1 : ‖StageThreeInverse.scaled K j - z‖ ≤ 1/2^19 := quadratic_scaled_error K χ hχ hk hc j hj'
  have h2 : ‖z-c‖ ≤ 1/2^19 := by
    simpa only [z, c, List.getElem?_eq_getElem hj, Option.getD_some] using
      near_sound (hnear j hj') (scaledBox_sound ha j)
  have h := norm_sub_le (StageThreeInverse.scaled K j-z) (c-z)
  rw [sub_sub_sub_cancel_right, norm_sub_rev c z] at h
  exact (h.trans (add_le_add h1 h2)).trans (by norm_num)

theorem quadraticBox_sound {q : ℕ} [NeZero q] (χ : ZMod q → ℂ)
    {a b : BSeries} (ha : Sound a (jet 2 (approximation 1 512)))
    (hb : Sound b (jet 2 (approximationPeriodic χ 512))) :
    Sound (fromCenter 7 (times a b)) (jet 0 (quadraticApprox χ)) := by
  have hne : (2:ℂ) ≠ 1 := by norm_num
  have hr := approximation_analytic (a := 1) (by norm_num) 512 hne
  have hp := approximationPeriodic_analytic χ 512 hne
  let f : ℂ → ℂ := fun s => approximation 1 512 s * approximationPeriodic χ 512 s
  have hf : AnalyticAt ℂ f 2 := hr.mul hp
  have hj : jet 2 f = jet 2 (approximation 1 512) * jet 2 (approximationPeriodic χ 512) :=
    StageThreeTaylor.mul hr hp
  unfold quadraticApprox
  change Sound (fromCenter 7 (times a b)) (jet 0 (fun w =>
    (1-w)^7 * (GridConjugation.coord w - 1) * f (GridConjugation.coord w)))
  rw [StageThreeCayleyJet.cayley 7 hf, hj]
  exact fromCenter_sound 7 (times_sound ha hb)

end OMA.StageThreeQuadraticBoxes

#print axioms OMA.StageThreeQuadraticBoxes.periodicBox_sound
#print axioms OMA.StageThreeQuadraticBoxes.periodicBoxWith_sound
#print axioms OMA.StageThreeQuadraticBoxes.fit_of_near
#print axioms OMA.StageThreeQuadraticBoxes.quadraticBox_sound
