import OMAReductions.R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1
import Mathlib

/-! A tangent line and parabola refute an overstrong polynomial separation claim. -/

open MvPolynomial Filter Topology

namespace PierceCounterexample

lemma parabola_difference (p : MvPolynomial (Fin 2) ℝ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t : ℝ,
      eval ![t, t ^ 2] p - eval ![t, 0] p = t ^ 2 * g t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      exact ⟨fun _ => 0, continuous_const, by simp⟩
  | add p q hp hq =>
      obtain ⟨g, hg, hgp⟩ := hp
      obtain ⟨h, hh, hhq⟩ := hq
      refine ⟨fun t => g t + h t, hg.add hh, fun t => ?_⟩
      calc
        eval ![t, t ^ 2] (p + q) - eval ![t, 0] (p + q) =
            (eval ![t, t ^ 2] p - eval ![t, 0] p) +
              (eval ![t, t ^ 2] q - eval ![t, 0] q) := by simp; ring
        _ = t ^ 2 * (g t + h t) := by rw [hgp, hhq]; ring
  | mul_X p i hp =>
      obtain ⟨g, hg, hgp⟩ := hp
      fin_cases i
      · refine ⟨fun t => t * g t, continuous_id.mul hg, fun t => ?_⟩
        simp only [map_mul, eval_X]
        change eval ![t, t ^ 2] p * t - eval ![t, 0] p * t = t ^ 2 * (t * g t)
        calc
          _ = (eval ![t, t ^ 2] p - eval ![t, 0] p) * t := by ring
          _ = (t ^ 2 * g t) * t := by rw [hgp t]
          _ = _ := by ring
      · refine ⟨fun t => eval ![t, t ^ 2] p,
          p.continuous_eval.comp (by fun_prop), fun t => ?_⟩
        simp
        ring

lemma no_separator (r : MvPolynomial (Fin 2) ℝ)
    (hS : ∀ t : ℝ, 0 ≤ eval ![t, 0] r)
    (hT : ∀ t : ℝ, eval ![t, t ^ 2] r ≤ -t) : False := by
  obtain ⟨g, hg, he⟩ := parabola_difference r
  have hlim : Tendsto (fun t : ℝ => t * g t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t * g t) := by fun_prop
    have hc0 : Tendsto (fun t : ℝ => t * g t) (𝓝 0) (𝓝 (0 * g 0)) :=
      hc.continuousAt
    simpa only [zero_mul] using hc0.mono_left nhdsWithin_le_nhds
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, t * g t ≤ -1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    have hs := hS t
    have ht' := hT t
    have he' := he t
    have hmul : t * (t * g t + 1) ≤ 0 := by nlinarith
    have : t * g t + 1 ≤ 0 := le_of_not_gt
      (fun h => (not_lt_of_ge hmul) (mul_pos hp h))
    linarith
  have hbad : (0 : ℝ) ≤ -1 := le_of_tendsto hlim hb
  norm_num at hbad

lemma semialgebraic_zero (p : MvPolynomial (Fin 2) ℝ) :
    PierceBirkhoff.IsSemiAlgebraic {x | eval x p = 0} := by
  refine ⟨Unit, fun _ => {p}, fun _ => ∅, inferInstance, ?_⟩
  ext x
  simp

theorem separation_false : ¬ (OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1.H1) := by
  intro h
  let Y : MvPolynomial (Fin 2) ℝ := X 1
  let P : MvPolynomial (Fin 2) ℝ := X 1 - X 0 ^ 2
  let S : Set (Fin 2 → ℝ) := {x | eval x Y = 0}
  let T : Set (Fin 2 → ℝ) := {x | eval x P = 0}
  have hSc : IsClosed S := isClosed_eq Y.continuous_eval continuous_const
  have hTc : IsClosed T := isClosed_eq P.continuous_eval continuous_const
  have hcompat : ∀ x, x ∈ S → x ∈ T → eval x (0 : MvPolynomial (Fin 2) ℝ) ≤
      eval x (-X 0 : MvPolynomial (Fin 2) ℝ) := by
    intro x hxS hxT
    change eval x Y = 0 at hxS
    change eval x P = 0 at hxT
    simp only [Y, eval_X] at hxS
    simp only [P, map_sub, map_pow, eval_X] at hxT
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
    simp [hx0]
  obtain ⟨r, hrS, hrT⟩ := h S T 0 (-X 0) hSc hTc
    (semialgebraic_zero Y) (semialgebraic_zero P) hcompat
  apply no_separator r
  · intro t
    have ht := hrS ![t, 0] (by simp [S, Y])
    simpa using ht
  · intro t
    have ht := hrT ![t, t ^ 2] (by simp [T, P])
    simpa using ht

end PierceCounterexample

theorem OMA.disproof : ¬ (OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1.H1) := by
  exact PierceCounterexample.separation_false
