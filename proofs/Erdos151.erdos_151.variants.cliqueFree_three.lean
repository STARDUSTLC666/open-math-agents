import FormalConjectures.ErdosProblems.«151»

/-!
The complement of a maximum independent set meets every clique containing an edge.
Original proof by Genbox; based on the revision by MMexicann at 8da583074d0.
Licensed under the Apache License, Version 2.0.
-/

theorem OMA.solution : type_of% @Erdos151.erdos_151.variants.cliqueFree_three := λ n G g ↦ by
  have ⟨s, i, m⟩ := G.maximumIndepSet_exists
  refine le_trans (csInf_le' ⟨sᶜ, λ t ⟨⟨c, _⟩, d⟩ ↦ ?_, rfl⟩) ?_
  · -- Two distinct vertices of the clique cannot both lie in s.
    simp_all [Set.Pairwise]
    grind [Finset.one_lt_card]
  · rw [s.card_compl]
    gcongr
    simp
    -- Every universally guaranteed size is bounded by the size of s in this graph.
    exact csSup_le' λ _ h ↦ let ⟨t, j, e⟩ := h G g; e ▸ m t j
