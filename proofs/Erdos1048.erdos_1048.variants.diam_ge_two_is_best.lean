import FormalConjectures.ErdosProblems.«1048»

/-! For a positive power of X the closed sublevel set is the unit disk. -/

open Metric Polynomial Erdos1043

theorem OMA.solution : type_of% @Erdos1048.erdos_1048.variants.diam_ge_two_is_best := by
  rintro (_ | n) hn
  · omega
  rw [show levelSet (X ^ (n+1) : ℂ[X]) = closedBall 0 1 by
        ext; simp [levelSet, pow_le_one_iff_of_nonneg],
      isPreconnected_closedBall.connectedComponentIn (by simp),
      ← ENNReal.ofReal_toReal isBounded_closedBall.ediam_ne_top, ← diam]
  norm_num [diam_closedBall_eq]
