import StageTwoPrimePower
import StageThreeWeightedMultiset

/-! Exact local ideal counts with arbitrary, possibly mixed residue degrees. -/
noncomputable section
namespace OMA.StageThreeLocalIdealCount

open NumberField Ideal UniqueFactorizationMonoid StageTwoIdealCount StageTwoPrimePower
open StageThreeWeightedMultiset
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {p e : ℕ}

private theorem nz (hp : p.Prime) (I : Fiber K (p^e)) : I.val ≠ ⊥ := by
  intro h
  apply pow_ne_zero e hp.ne_zero
  simpa [h] using I.property.symm

private theorem factor_over (hp : p.Prime) (I : Fiber K (p^e)) {Q : Ideal (𝓞 K)}
    (hQ : Q ∈ normalizedFactors I.val) : Q ∈ above K p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hprime, hle⟩ := (Ideal.mem_normalizedFactors_iff (nz hp I)).mp hQ
  refine ⟨hprime, (liesOver_iff _ _).mpr ?_⟩
  apply (Int.ideal_span_isMaximal_of_prime p).eq_of_le (comap_ne_top _ hprime.ne_top)
  rw [span_singleton_le_iff_mem, mem_comap, map_natCast]
  apply hprime.mem_of_pow_mem e
  simpa only [I.property, Nat.cast_pow] using hle I.val.absNorm_mem

private def raw (s : Multiset (above K p)) : Multiset (Ideal (𝓞 K)) := s.map Subtype.val

private def factors (hp : p.Prime) (I : Fiber K (p^e)) : Multiset (above K p) :=
  (normalizedFactors I.val).attach.map fun Q => ⟨Q.1, factor_over hp I Q.2⟩

private theorem raw_factors (hp : p.Prime) (I : Fiber K (p^e)) :
    raw (factors hp I) = normalizedFactors I.val := by
  simp only [raw, factors, Multiset.map_map, Function.comp_def, Multiset.attach_map_val]

private theorem factors_prod (hp : p.Prime) (s : Multiset (above K p)) :
    normalizedFactors (raw s).prod = raw s := by
  apply normalizedFactors_prod_of_prime
  intro Q hQ
  obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hQ
  exact prime_of_mem_primesOver (by simp [hp.ne_zero]) q.property

private theorem norm_prod (s : Multiset (above K p)) :
    (raw s).prod.absNorm = p ^ weight (fun Q : above K p => Q.val.inertiaDeg ℤ) s := by
  induction s using Multiset.induction_on with
  | empty => simp [raw]
  | cons Q s ih =>
    have : Q.val.IsPrime := Q.property.1
    have : Q.val.LiesOver (span {(p:ℤ)}) := Q.property.2
    have hQ := Ideal.pow_inertiaDeg p Q.val
    simp only [raw, Multiset.map_cons, Multiset.prod_cons, map_mul, ← hQ, weight_cons, pow_add]
    exact congrArg (p ^ Q.val.inertiaDeg ℤ * ·) ih

private theorem total_degree (hp : p.Prime) (I : Fiber K (p^e)) :
    weight (fun Q : above K p => Q.val.inertiaDeg ℤ) (factors hp I) = e := by
  apply Nat.pow_right_injective hp.one_lt
  change p ^ weight (fun Q : above K p => Q.val.inertiaDeg ℤ) (factors hp I) = p^e
  rw [← norm_prod, raw_factors, Ideal.prod_normalizedFactors_eq_self (nz hp I), I.property]

/-- Prime ideal factorization is an exact weighted-multiset parametrization.
No uniformity of residue degrees is assumed, and ramification introduces no extra choices. -/
def weightedEquiv (hp : p.Prime) (e : ℕ) :
    {s : Multiset (above K p) // weight (fun Q => Q.val.inertiaDeg ℤ) s = e} ≃
      Fiber K (p^e) where
  toFun s := ⟨(raw s.val).prod, (norm_prod s.val).trans (by rw [s.property])⟩
  invFun I := ⟨factors hp I, total_degree hp I⟩
  left_inv s := by
    apply Subtype.ext
    apply Multiset.map_injective (f := Subtype.val) Subtype.val_injective
    exact (raw_factors hp _).trans (factors_prod hp s.val)
  right_inv I := Subtype.ext <| (congrArg Multiset.prod (raw_factors hp I)).trans
    (Ideal.prod_normalizedFactors_eq_self (nz hp I))

/-- Any finite labeling of the distinct primes, with their true residue degrees,
turns the actual ideal count into a finite computable local coefficient. -/
theorem count_eq_of_equiv {α : Type} [Fintype α] [DecidableEq α] (hp : p.Prime)
    (q : above K p ≃ α) (w : α → ℕ)
    (hw : ∀ Q : above K p, Q.val.inertiaDeg ℤ = w (q Q)) (e : ℕ) :
    Nat.card (Fiber K (p^e)) = localCoeff w e := by
  classical
  have hpos (a : α) : 0 < w a := by
    have : (q.symm a).val.IsPrime := (q.symm a).property.1
    have h := (q.symm a).val.inertiaDeg_pos ℤ
    simpa only [hw, q.apply_symm_apply] using h
  have hweight : (fun Q : above K p => Q.val.inertiaDeg ℤ) = w ∘ q := funext hw
  calc
    Nat.card (Fiber K (p^e)) =
        Nat.card {s : Multiset (above K p) // weight (fun Q => Q.val.inertiaDeg ℤ) s = e} :=
      Nat.card_congr (weightedEquiv hp e).symm
    _ = Nat.card {s : Multiset α // weight w s = e} := by
      rw [hweight]
      exact Nat.card_congr (mapEquiv q w e)
    _ = localCoeff w e := card_eq_localCoeff w hpos e

end OMA.StageThreeLocalIdealCount

#print axioms OMA.StageThreeLocalIdealCount.weightedEquiv
#print axioms OMA.StageThreeLocalIdealCount.count_eq_of_equiv
