import StageThreeRationalData
import StageThreeRationalBoxes

/-! Replay all rational coefficient calculations in the Lean kernel. -/
noncomputable section
namespace OMA.StageThreeRationalReplay
open StageThreeFixed StageThreeRationalData StageThreeRationalBoxes
open StageThreeRationalFast StageThreeApproximationBoxes StageThreeCayleyBoxes StageThreeSeriesBoxes

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def logAt (i : ℕ) : Box := logs[i]?.getD (integer 0)

private theorem logs0 : ∀ i : Fin 32, logAt (0+i.val) =
    StageThreeLogs.logNat (1+(0+i.val)) := by decide +kernel
private theorem logs1 : ∀ i : Fin 32, logAt (32+i.val) =
    StageThreeLogs.logNat (1+(32+i.val)) := by decide +kernel
private theorem logs2 : ∀ i : Fin 32, logAt (64+i.val) =
    StageThreeLogs.logNat (1+(64+i.val)) := by decide +kernel
private theorem logs3 : ∀ i : Fin 32, logAt (96+i.val) =
    StageThreeLogs.logNat (1+(96+i.val)) := by decide +kernel
private theorem logs4 : ∀ i : Fin 32, logAt (128+i.val) =
    StageThreeLogs.logNat (1+(128+i.val)) := by decide +kernel
private theorem logs5 : ∀ i : Fin 32, logAt (160+i.val) =
    StageThreeLogs.logNat (1+(160+i.val)) := by decide +kernel
private theorem logs6 : ∀ i : Fin 32, logAt (192+i.val) =
    StageThreeLogs.logNat (1+(192+i.val)) := by decide +kernel
private theorem logs7 : ∀ i : Fin 32, logAt (224+i.val) =
    StageThreeLogs.logNat (1+(224+i.val)) := by decide +kernel
private theorem logs8 : ∀ i : Fin 32, logAt (256+i.val) =
    StageThreeLogs.logNat (1+(256+i.val)) := by decide +kernel
private theorem logs9 : ∀ i : Fin 32, logAt (288+i.val) =
    StageThreeLogs.logNat (1+(288+i.val)) := by decide +kernel
private theorem logs10 : ∀ i : Fin 32, logAt (320+i.val) =
    StageThreeLogs.logNat (1+(320+i.val)) := by decide +kernel
private theorem logs11 : ∀ i : Fin 32, logAt (352+i.val) =
    StageThreeLogs.logNat (1+(352+i.val)) := by decide +kernel
private theorem logs12 : ∀ i : Fin 32, logAt (384+i.val) =
    StageThreeLogs.logNat (1+(384+i.val)) := by decide +kernel
private theorem logs13 : ∀ i : Fin 32, logAt (416+i.val) =
    StageThreeLogs.logNat (1+(416+i.val)) := by decide +kernel
private theorem logs14 : ∀ i : Fin 32, logAt (448+i.val) =
    StageThreeLogs.logNat (1+(448+i.val)) := by decide +kernel
private theorem logs15 : ∀ i : Fin 32, logAt (480+i.val) =
    StageThreeLogs.logNat (1+(480+i.val)) := by decide +kernel

private theorem log_checked (i : ℕ) (hi : i < 512) : logAt i = StageThreeLogs.logNat (1+i) := by
  have e : i = i/32*32+i%32 := by omega
  let k : Fin 32 := ⟨i%32, by omega⟩
  have h (a : ℕ) (ha : a < 16) :
      logAt (a*32+k.val) = StageThreeLogs.logNat (1+(a*32+k.val)) := by
    interval_cases a
    · exact logs0 k
    · exact logs1 k
    · exact logs2 k
    · exact logs3 k
    · exact logs4 k
    · exact logs5 k
    · exact logs6 k
    · exact logs7 k
    · exact logs8 k
    · exact logs9 k
    · exact logs10 k
    · exact logs11 k
    · exact logs12 k
    · exact logs13 k
    · exact logs14 k
    · exact logs15 k
  have h' := h (i/32) (by omega)
  change logAt (i/32*32+i%32) = _ at h'
  rwa [← e] at h'

private theorem log_sound (i : ℕ) (hi : i < 513) :
    Contains (logAt i) (Real.log ((i:ℝ)+1)) := by
  have h : logAt i = StageThreeLogs.logNat (1+i) := by
    by_cases h : i < 512
    · exact log_checked _ h
    · obtain rfl : i = 512 := by omega
      decide +kernel
  rw [h]
  simpa only [Nat.cast_add, Nat.cast_one, add_comm] using
    StageThreeLogs.logNat_sound (n := 1+i) (by omega)

def inputs : BSeries := inputBoxes logAt

def checkedInputs : BSeries := fun j => table[j]?.getD (inputs j)

def approximant : BSeries := fromCenter 6 checkedInputs

private theorem check_value (j : Fin 27)
    (ha : StageThreeFixed.sum (fun i => coeffBox (logAt i) (1+i) 2 j.val) 512 = a)
    (hb : endpoint (logAt 512) 513 j.val = b)
    (ht : table[j.val]? = some (StageThreeFixed.add a b)) :
    checkedInputs j = inputs j := by
  simp only [checkedInputs,ht,Option.getD_some,inputs,inputBoxes,plus,sums]
  rw [ha,hb]

private theorem input0 : checkedInputs 0 = inputs 0 :=
  check_value (0 : Fin 27) (a := c0) (b := e0) (by decide +kernel) (by decide +kernel) rfl
private theorem input1 : checkedInputs 1 = inputs 1 :=
  check_value (1 : Fin 27) (a := c1) (b := e1) (by decide +kernel) (by decide +kernel) rfl
private theorem input2 : checkedInputs 2 = inputs 2 :=
  check_value (2 : Fin 27) (a := c2) (b := e2) (by decide +kernel) (by decide +kernel) rfl
private theorem input3 : checkedInputs 3 = inputs 3 :=
  check_value (3 : Fin 27) (a := c3) (b := e3) (by decide +kernel) (by decide +kernel) rfl
private theorem input4 : checkedInputs 4 = inputs 4 :=
  check_value (4 : Fin 27) (a := c4) (b := e4) (by decide +kernel) (by decide +kernel) rfl
private theorem input5 : checkedInputs 5 = inputs 5 :=
  check_value (5 : Fin 27) (a := c5) (b := e5) (by decide +kernel) (by decide +kernel) rfl
private theorem input6 : checkedInputs 6 = inputs 6 :=
  check_value (6 : Fin 27) (a := c6) (b := e6) (by decide +kernel) (by decide +kernel) rfl
private theorem input7 : checkedInputs 7 = inputs 7 :=
  check_value (7 : Fin 27) (a := c7) (b := e7) (by decide +kernel) (by decide +kernel) rfl
private theorem input8 : checkedInputs 8 = inputs 8 :=
  check_value (8 : Fin 27) (a := c8) (b := e8) (by decide +kernel) (by decide +kernel) rfl
private theorem input9 : checkedInputs 9 = inputs 9 :=
  check_value (9 : Fin 27) (a := c9) (b := e9) (by decide +kernel) (by decide +kernel) rfl
private theorem input10 : checkedInputs 10 = inputs 10 :=
  check_value (10 : Fin 27) (a := c10) (b := e10) (by decide +kernel) (by decide +kernel) rfl
private theorem input11 : checkedInputs 11 = inputs 11 :=
  check_value (11 : Fin 27) (a := c11) (b := e11) (by decide +kernel) (by decide +kernel) rfl
private theorem input12 : checkedInputs 12 = inputs 12 :=
  check_value (12 : Fin 27) (a := c12) (b := e12) (by decide +kernel) (by decide +kernel) rfl
private theorem input13 : checkedInputs 13 = inputs 13 :=
  check_value (13 : Fin 27) (a := c13) (b := e13) (by decide +kernel) (by decide +kernel) rfl
private theorem input14 : checkedInputs 14 = inputs 14 :=
  check_value (14 : Fin 27) (a := c14) (b := e14) (by decide +kernel) (by decide +kernel) rfl
private theorem input15 : checkedInputs 15 = inputs 15 :=
  check_value (15 : Fin 27) (a := c15) (b := e15) (by decide +kernel) (by decide +kernel) rfl
private theorem input16 : checkedInputs 16 = inputs 16 :=
  check_value (16 : Fin 27) (a := c16) (b := e16) (by decide +kernel) (by decide +kernel) rfl
private theorem input17 : checkedInputs 17 = inputs 17 :=
  check_value (17 : Fin 27) (a := c17) (b := e17) (by decide +kernel) (by decide +kernel) rfl
private theorem input18 : checkedInputs 18 = inputs 18 :=
  check_value (18 : Fin 27) (a := c18) (b := e18) (by decide +kernel) (by decide +kernel) rfl
private theorem input19 : checkedInputs 19 = inputs 19 :=
  check_value (19 : Fin 27) (a := c19) (b := e19) (by decide +kernel) (by decide +kernel) rfl
private theorem input20 : checkedInputs 20 = inputs 20 :=
  check_value (20 : Fin 27) (a := c20) (b := e20) (by decide +kernel) (by decide +kernel) rfl
private theorem input21 : checkedInputs 21 = inputs 21 :=
  check_value (21 : Fin 27) (a := c21) (b := e21) (by decide +kernel) (by decide +kernel) rfl
private theorem input22 : checkedInputs 22 = inputs 22 :=
  check_value (22 : Fin 27) (a := c22) (b := e22) (by decide +kernel) (by decide +kernel) rfl
private theorem input23 : checkedInputs 23 = inputs 23 :=
  check_value (23 : Fin 27) (a := c23) (b := e23) (by decide +kernel) (by decide +kernel) rfl
private theorem input24 : checkedInputs 24 = inputs 24 :=
  check_value (24 : Fin 27) (a := c24) (b := e24) (by decide +kernel) (by decide +kernel) rfl
private theorem input25 : checkedInputs 25 = inputs 25 :=
  check_value (25 : Fin 27) (a := c25) (b := e25) (by decide +kernel) (by decide +kernel) rfl
private theorem input26 : checkedInputs 26 = inputs 26 :=
  check_value (26 : Fin 27) (a := c26) (b := e26) (by decide +kernel) (by decide +kernel) rfl

private theorem checkedInputs_eq : checkedInputs = inputs := by
  funext j
  by_cases h : j < 27
  · interval_cases j
    · exact input0
    · exact input1
    · exact input2
    · exact input3
    · exact input4
    · exact input5
    · exact input6
    · exact input7
    · exact input8
    · exact input9
    · exact input10
    · exact input11
    · exact input12
    · exact input13
    · exact input14
    · exact input15
    · exact input16
    · exact input17
    · exact input18
    · exact input19
    · exact input20
    · exact input21
    · exact input22
    · exact input23
    · exact input24
    · exact input25
    · exact input26
  · have hnone : table[j]? = none := by
      apply Array.getElem?_eq_none
      rwa [table_size, ← not_lt]
    simp only [checkedInputs, hnone, Option.getD_none]

theorem inputs_sound : Sound checkedInputs
    (StageThreeTaylor.jet 2 (StageThreeRationalAnalytic.approximation 1 512)) := by
  rw [StageThreeFiniteTaylor.jet_approximation (by norm_num : 0 < (1:ℝ)) 512,
    checkedInputs_eq, inputs]
  exact inputBoxes_sound log_sound

theorem approximant_sound :
    Sound approximant (StageThreeTaylor.jet 0 StageThreeRationalAnalytic.rationalApprox) := by
  have ha := StageThreeRationalAnalytic.approximation_analytic (a := 1) (by norm_num)
    512 (by norm_num : (2:ℂ) ≠ 1)
  change Sound approximant (StageThreeTaylor.jet 0 (fun w => (1-w)^6 * (GridConjugation.coord w-1) *
    StageThreeRationalAnalytic.approximation 1 512 (GridConjugation.coord w)))
  rw [StageThreeCayleyJet.cayley 6 ha,
    StageThreeFiniteTaylor.jet_approximation (by norm_num : 0 < (1:ℝ)) 512,
    approximant, checkedInputs_eq, inputs]
  exact fromCenter_sound 6 (inputBoxes_sound log_sound)

private theorem near_batch0 : ∀ j : Fin 9, Near (scaledBox approximant (0+j.val)) (center (0+j.val)) := by
  decide +kernel
private theorem near_batch1 : ∀ j : Fin 9, Near (scaledBox approximant (9+j.val)) (center (9+j.val)) := by
  decide +kernel
private theorem near_batch2 : ∀ j : Fin 9, Near (scaledBox approximant (18+j.val)) (center (18+j.val)) := by
  decide +kernel

theorem checked_near (j : ℕ) (hj : j < 27) : Near (scaledBox approximant j) (center j) := by
  let k : Fin 9 := ⟨j%9,by omega⟩
  have h (a : ℕ) (ha : a < 3) : Near (scaledBox approximant (a*9+k.val)) (center (a*9+k.val)) := by
    interval_cases a
    · exact near_batch0 k
    · exact near_batch1 k
    · exact near_batch2 k
  have hs := h (j/9) (by omega)
  change Near (scaledBox approximant (j/9*9+j%9)) _ at hs
  rwa [show j/9*9+j%9 = j by omega] at hs

theorem rational_fit : StageThreeBudget.FitsCoarse (StageThreeInverseChecks.rowAt 0) ℚ := by
  intro j hj
  have hlength : (StageTwoKernel.centers (StageThreeInverseChecks.rowAt 0)).length=27 := by
    rw [StageTwoKernel.centers,List.length_map]
    exact (StageThreeInverseChecks.checked (0:Fin 68)).2.1
  have hj' : j < 27 := by simpa only [hlength] using hj
  have ha := StageThreeRationalAnalytic.rational_scaled_error j hj'
  have hb := near_sound (checked_near j hj') (scaledBox_sound approximant_sound j)
  let t := (((3/4:ℝ)^j:ℝ):ℂ) * StageThreeCauchy.coeff StageThreeRationalAnalytic.rationalApprox 0 j
  have h := norm_sub_le (StageThreeInverse.scaled ℚ j-t) ((center j:ℂ)/2^33-t)
  rw [sub_sub_sub_cancel_right, norm_sub_rev ((center j:ℂ)/2^33)] at h
  have fit : ‖StageThreeInverse.scaled ℚ j - (center j:ℂ)/2^33‖ ≤ 1/2^18 :=
    (h.trans (add_le_add ha hb)).trans (by norm_num)
  simpa only [center, List.getElem?_eq_getElem hj, Option.getD_some] using fit

theorem rational_pass : OMA.LocalRootCriterion.Pass ℚ (3/4) 4 := by
  have h := StageThreeInverseChecks.checked (0:Fin 68)
  exact StageThreeBudget.pass_of_coarse _ h.2.1 h.2.2
    (StageThreeBudget.checked_coarse (0:Fin 68)) ℚ rational_fit

end OMA.StageThreeRationalReplay

#print axioms OMA.StageThreeRationalReplay.inputs_sound
#print axioms OMA.StageThreeRationalReplay.checked_near
#print axioms OMA.StageThreeRationalReplay.rational_fit
#print axioms OMA.StageThreeRationalReplay.rational_pass
