import StageThreeInverseData

/-! Kernel checks of the 27-coefficient intervals and their polynomial inverses. -/
namespace OMA.StageThreeInverseChecks
open StageTwoKernel StageThreeInverseData

def rowAt (j : ℕ) : Row := (rows[j]?).getD ⟨[],[],0⟩

def Checked (j : ℕ) : Prop :=
  OK (rowAt j) ∧ (rowAt j).floors.length = 27 ∧ (rowAt j).bits = 32

instance (j : ℕ) : Decidable (Checked j) := by unfold Checked; infer_instance

-- Check four rows at a time to bound the recursion depth of kernel evaluation.
section
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
private theorem batch0 : ∀ j : Fin 4, Checked (0+j.val) := by decide +kernel
private theorem batch1 : ∀ j : Fin 4, Checked (4+j.val) := by decide +kernel
private theorem batch2 : ∀ j : Fin 4, Checked (8+j.val) := by decide +kernel
private theorem batch3 : ∀ j : Fin 4, Checked (12+j.val) := by decide +kernel
private theorem batch4 : ∀ j : Fin 4, Checked (16+j.val) := by decide +kernel
private theorem batch5 : ∀ j : Fin 4, Checked (20+j.val) := by decide +kernel
private theorem batch6 : ∀ j : Fin 4, Checked (24+j.val) := by decide +kernel
private theorem batch7 : ∀ j : Fin 4, Checked (28+j.val) := by decide +kernel
private theorem batch8 : ∀ j : Fin 4, Checked (32+j.val) := by decide +kernel
private theorem batch9 : ∀ j : Fin 4, Checked (36+j.val) := by decide +kernel
private theorem batch10 : ∀ j : Fin 4, Checked (40+j.val) := by decide +kernel
private theorem batch11 : ∀ j : Fin 4, Checked (44+j.val) := by decide +kernel
private theorem batch12 : ∀ j : Fin 4, Checked (48+j.val) := by decide +kernel
private theorem batch13 : ∀ j : Fin 4, Checked (52+j.val) := by decide +kernel
private theorem batch14 : ∀ j : Fin 4, Checked (56+j.val) := by decide +kernel
private theorem batch15 : ∀ j : Fin 4, Checked (60+j.val) := by decide +kernel
private theorem batch16 : ∀ j : Fin 4, Checked (64+j.val) := by decide +kernel
end

theorem checked (i : Fin 68) : Checked i.val := by
  have h : ∀ (q : Fin 17) (k : Fin 4), Checked (q.val*4+k.val) := by
    intro ⟨q,hq⟩ k
    change Checked (q*4+k.val)
    interval_cases q
    · exact batch0 k
    · exact batch1 k
    · exact batch2 k
    · exact batch3 k
    · exact batch4 k
    · exact batch5 k
    · exact batch6 k
    · exact batch7 k
    · exact batch8 k
    · exact batch9 k
    · exact batch10 k
    · exact batch11 k
    · exact batch12 k
    · exact batch13 k
    · exact batch14 k
    · exact batch15 k
    · exact batch16 k
  have hi := i.isLt
  have hq : i.val / 4 < 17 := by omega
  have hr : i.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have h' := h ⟨i.val / 4,hq⟩ ⟨i.val % 4,hr⟩
  change Checked (i.val / 4 * 4 + i.val % 4) at h'
  rwa [show i.val / 4 * 4 + i.val % 4 = i.val by omega] at h'

end OMA.StageThreeInverseChecks
#print axioms OMA.StageThreeInverseChecks.checked
