import StageTwoPrimePower
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.RamificationInertia.Basic

/-! A degree-three local majorant for ideal counts. Each prime ideal is
repeated according to its residue degree to obtain an ordinary multiset. -/
noncomputable section
namespace OMA.StageThreeCubicIdealCount

open NumberField Ideal UniqueFactorizationMonoid StageTwoIdealCount StageTwoPrimePower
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

private def expand (s : Multiset (above K p)) : Multiset (above K p) :=
  s.bind fun Q => Multiset.replicate (Q.val.inertiaDeg ℤ) Q

omit [NumberField K] in
private theorem expand_count (s : Multiset (above K p)) (Q : above K p) :
    (expand s).count Q = Q.val.inertiaDeg ℤ * s.count Q := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [expand]
  | cons P s ih =>
    have ih' := ih
    change Multiset.count Q (s.bind fun Q => Multiset.replicate (Q.val.inertiaDeg ℤ) Q) =
      Q.val.inertiaDeg ℤ * Multiset.count Q s at ih'
    by_cases h : P = Q
    · subst P
      unfold expand
      rw [Multiset.cons_bind, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_cons_self]
      rw [ih']
      ring
    · unfold expand
      rw [Multiset.cons_bind, Multiset.count_add, Multiset.count_replicate, if_neg h,
        ih', Multiset.count_cons_of_ne (Ne.symm h), zero_add]

private theorem expand_injective : Function.Injective (expand (K := K) (p := p)) := by
  classical
  intro s t h
  ext Q
  have : Q.val.IsPrime := Q.property.1
  have hh := congrArg (Multiset.count Q) h
  rw [expand_count, expand_count] at hh
  exact Nat.eq_of_mul_eq_mul_left (Q.val.inertiaDeg_pos ℤ) hh

private theorem norm_raw (s : Multiset (above K p)) :
    (raw s).prod.absNorm = p^(expand s).card := by
  induction s using Multiset.induction_on with
  | empty => simp [raw, expand]
  | cons Q s ih =>
    have : Q.val.IsPrime := Q.property.1
    have : Q.val.LiesOver (span {(p:ℤ)}) := Q.property.2
    have hQ := Ideal.pow_inertiaDeg p Q.val
    have hcard : (expand (Q ::ₘ s)).card = Q.val.inertiaDeg ℤ + (expand s).card := by
      simp [expand, Multiset.card_bind, Multiset.card_replicate]
    simp only [raw, Multiset.map_cons, Multiset.prod_cons, map_mul, ← hQ]
    rw [hcard, pow_add]
    exact congrArg (p ^ Q.val.inertiaDeg ℤ * ·) ih

private theorem expanded_card (hp : p.Prime) (I : Fiber K (p^e)) :
    (expand (factors hp I)).card = e := by
  apply (Nat.pow_right_injective hp.one_lt)
  change p^(expand (factors hp I)).card = p^e
  rw [← norm_raw, raw_factors, Ideal.prod_normalizedFactors_eq_self (nz hp I), I.property]

private def encode (hp : p.Prime) (I : Fiber K (p^e)) : Sym (above K p) e :=
  ⟨expand (factors hp I), expanded_card hp I⟩

private theorem encode_injective (hp : p.Prime) :
    Function.Injective (encode (K := K) (e := e) hp) := by
  intro I J h
  have hfac := expand_injective (congrArg Subtype.val h)
  have hraw := congrArg raw hfac
  rw [raw_factors, raw_factors] at hraw
  apply Subtype.ext
  exact (Ideal.prod_normalizedFactors_eq_self (nz hp I)).symm.trans
    ((congrArg Multiset.prod hraw).trans (Ideal.prod_normalizedFactors_eq_self (nz hp J)))

private theorem above_card (hp : p.Prime) (hd : Module.finrank ℚ K ≤ 3) :
    Nat.card (above K p) ≤ 3 := by
  let : Fact p.Prime := ⟨hp⟩
  let : (span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hs := Ideal.sum_ramification_inertia_eq_finrank (span {(p : ℤ)}) (𝓞 K)
  rw [RingOfIntegers.rank] at hs
  refine le_trans ?_ (hs.le.trans hd)
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro Q _
  have : Q.val.IsPrime := Q.property.1
  have hR : 0 < Q.val.ramificationIdx ℤ := Q.val.ramificationIdx_pos ℤ
  have hI : 0 < Q.val.inertiaDeg ℤ := Q.val.inertiaDeg_pos ℤ
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hR.ne' hI.ne')

/-- Ideal counts of a degree-at-most-three field at a rational prime power
are bounded by the threefold divisor function's local coefficients. -/
theorem prime_power_count_le (hp : p.Prime) (hd : Module.finrank ℚ K ≤ 3) (e : ℕ) :
    Nat.card (Fiber K (p^e)) ≤ Nat.multichoose 3 e := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : (span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hcard : Fintype.card (above K p) ≤ Fintype.card (Fin 3) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using above_card hp hd
  let label : above K p ↪ Fin 3 :=
    (Fintype.equivFin (above K p)).toEmbedding.trans (Fin.castLEEmb hcard)
  let f := fun I : Fiber K (p^e) => Sym.map label (encode hp I)
  have hf : Function.Injective f := (Sym.map_injective label.injective e).comp (encode_injective hp)
  have h := Nat.card_le_card_of_injective f hf
  simpa only [Sym.natCard_sym_eq_multichoose, Nat.card_fin] using h

end OMA.StageThreeCubicIdealCount

#print axioms OMA.StageThreeCubicIdealCount.prime_power_count_le
