import PresentationAudit
import StageTwoComplete

/-! The remaining diagonal assertion after the verified stage two. -/
namespace OMA.StageThreeStart
open PresentationTests

theorem remaining_stages : SiteH2 ↔ ∀ B : ℕ, 3 ≤ B → ∃ n ≥ B, stage B n := by
  refine PresentationAudit.remaining_stages.trans ⟨fun h B hB => h B (by omega), ?_⟩
  intro h B hB
  by_cases h3 : 3 ≤ B
  · exact h B h3
  · have : B = 2 := by omega
    subst B
    exact ⟨2, le_rfl, StageTwoComplete.stage_two⟩

end OMA.StageThreeStart
#print axioms OMA.StageThreeStart.remaining_stages
