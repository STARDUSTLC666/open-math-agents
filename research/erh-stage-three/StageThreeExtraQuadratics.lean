import StageThreeExtraQuadraticSymbols
import StageTwoPrimePower

/-! Count ideals in the four new quadratic fields using their integral power bases. -/
noncomputable section
namespace OMA.StageThreeExtraQuadratics

open Polynomial NumberField Ideal StageThreeExtraQuadraticOrders StageThreeExtraQuadraticSymbols
open StageTwoPrimePower StageTwoIdealCount UniqueFactorizationMonoid
open scoped Polynomial NumberField

section Splitting

variable (d : Family) (p : ℕ) [hp : Fact p.Prime]
private theorem good : ¬p ∣ RingOfIntegers.exponent (theta d) := by
  rw [exponent_one]; exact hp.out.not_dvd_one
private abbrev fs := RingOfIntegers.monicFactorsMod (theta d) p
private abbrev prEquiv := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (good d p)
private theorem data' (s : Finset (ZMod p)[X]) (hs : fs d p = s) (f : ℕ)
    (hdeg : ∀ q ∈ s, q.natDegree = f) : (above (K d) p).ncard = s.card ∧ Uniform (K d) p f := by
  constructor
  · change Nat.card (above (K d) p) = _
    rw [Nat.card_congr (prEquiv d p), Nat.card_eq_fintype_card, Fintype.card_coe]
    exact congrArg Finset.card hs
  · intro P
    let q := prEquiv d p P
    have h := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' (good d p) q.2
    change ((prEquiv d p).symm ((prEquiv d p) P)).val.inertiaDeg ℤ = q.val.natDegree at h
    rw [Equiv.symm_apply_apply] at h
    exact h.trans (hdeg _ (hs ▸ q.2))

private theorem fs_eq : fs d p = (normalizedFactors (poly d (ZMod p))).toFinset := by
  simp only [fs,RingOfIntegers.monicFactorsMod,theta_minpoly, poly_map]

private abbrev lin (x : ZMod p) := X-C x
private theorem two_linear {x y : ZMod p} (h : poly d (ZMod p) = lin p x * lin p y) :
    fs d p = {lin p x, lin p y} := by
  rw [fs_eq, h, normalizedFactors_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    normalizedFactors_irreducible (irreducible_X_sub_C _), normalizedFactors_irreducible (irreducible_X_sub_C _),
    (monic_X_sub_C x).normalize_eq_self,(monic_X_sub_C y).normalize_eq_self]
  simp

theorem count_split {x y : ZMod p} (hxy : x ≠ y) (h : poly d (ZMod p) = lin p x * lin p y) (e : ℕ) :
    Nat.card (Fiber (K d) (p^e)) = e+1 := by
  have hn : lin p x ≠ lin p y := by
    intro h'; apply hxy; apply Polynomial.C_injective; exact sub_right_inj.mp h'
  obtain ⟨hc,hf⟩ := data' d p _ (two_linear d p h) 1 (by simp [lin])
  exact StageTwoPrimePower.split hp.out (by simpa [hn] using hc) hf e

theorem count_ramified {x : ZMod p} (h : poly d (ZMod p) = lin p x * lin p x) (e : ℕ) :
    Nat.card (Fiber (K d) (p^e)) = 1 := by
  obtain ⟨hc,hf⟩ := data' d p _ (two_linear d p h) 1 (by simp [lin])
  exact ramified hp.out (by simpa using hc) hf e

theorem count_inert (hn : ∀ x : ZMod p, ¬ (poly d (ZMod p)).IsRoot x) (e : ℕ) :
    Nat.card (Fiber (K d) (p^e)) = if Even e then 1 else 0 := by
  have hir := irreducible_of_degree_le_three_of_not_isRoot (p := poly d (ZMod p))
    (by rw [poly_degree]; decide) hn
  have hs : fs d p = {poly d (ZMod p)} := by
    rw [fs_eq, normalizedFactors_irreducible hir, (poly_monic ..).normalize_eq_self]; simp
  obtain ⟨hc,hf⟩ := data' d p _ hs 2 (by simp [poly_degree])
  exact inert hp.out (by simpa using hc) hf e

theorem factor {x y : ZMod p} (hs : x+y = (b d : ZMod p)) (hm : x*y = -(a d : ZMod p)) :
    poly d (ZMod p) = (X-C x)*(X-C y) := by
  unfold poly; rw [← hs, show (a d: ZMod p) = -(x*y) by rw [hm,neg_neg]]
  simp only [map_add,map_neg,map_mul]; ring

theorem no_root_of_nonsquare (hn : ¬IsSquare (disc d : ZMod p)) (x : ZMod p) :
    ¬ (poly d (ZMod p)).IsRoot x := by
  intro hx; apply hn; refine ⟨2*x-b d, ?_⟩
  simp [IsRoot,poly] at hx
  push_cast [disc]; linear_combination -4 * hx

theorem from_square (h2 : (2:ZMod p) ≠ 0) {s : ZMod p} (hs : (disc d:ZMod p) = s*s) :
    poly d (ZMod p) = (X-C (((b d:ZMod p)+s)/2))*(X-C (((b d:ZMod p)-s)/2)) := by
  apply factor
  · field_simp; ring
  · push_cast [disc] at hs; field_simp; linear_combination hs


end Splitting

private theorem at_two (d : Family) (e : ℕ) :
    Nat.card (Fiber (K d) (2^e)) = expected d 2 e := by
  have inert_at_two (d : Family) (hval : val d (2 : ZMod (modulus d)) = -1)
      (hn : ∀ x : ZMod 2, ¬ (poly d (ZMod 2)).IsRoot x) :
      Nat.card (Fiber (K d) (2^e)) = expected d 2 e := by
    simpa [expected, hval] using count_inert d 2 hn e
  cases d with
  | neg11 =>
    apply inert_at_two .neg11 (by decide +kernel)
    simp only [IsRoot, poly, eval_sub, eval_pow, eval_X, eval_add, eval_mul, eval_C]
    decide +kernel
  | pos13 =>
    apply inert_at_two .pos13 (by decide +kernel)
    simp only [IsRoot, poly, eval_sub, eval_pow, eval_X, eval_add, eval_mul, eval_C]
    decide +kernel
  | pos17 =>
    have hv : val .pos17 (2 : ZMod (modulus .pos17)) = 1 := by decide +kernel
    have hf := factor .pos17 2 (x := 0) (y := 1) (by decide) (by decide)
    simpa [expected, hv] using count_split .pos17 2 (by decide) hf e
  | pos21 =>
    apply inert_at_two .pos21 (by decide +kernel)
    simp only [IsRoot, poly, eval_sub, eval_pow, eval_X, eval_add, eval_mul, eval_C]
    decide +kernel

theorem local_counts (d : Family) : ∀ p e : ℕ, p.Prime → Nat.card (Fiber (K d) (p^e)) = expected d p e := by
  intro p e hp
  by_cases h2 : p = 2
  · subst p; exact at_two d e
  let : Fact p.Prime := ⟨hp⟩
  have ht := symbol (p := p) h2 d
  have hc : (2:ZMod p) ≠ 0 := by simpa using ZMod.prime_ne_zero p 2 h2
  rcases values_three d (p : ZMod (modulus d)) with h | h | h
  · have hz := (legendreSym.eq_zero_iff p _).mp (ht.trans h)
    have hf := from_square d p hc (s := 0) (by rw [hz,zero_mul])
    simp only [add_zero,sub_zero] at hf
    simpa [expected,h] using count_ramified d p hf e
  · have hn : (disc d : ZMod p) ≠ 0 := fun hz => by
      have h0 := (legendreSym.eq_zero_iff p _).mpr hz; omega
    obtain ⟨s,hs⟩ := (legendreSym.eq_one_iff p hn).mp (ht.trans h)
    have hxy : ((b d:ZMod p)+s)/2 ≠ ((b d:ZMod p)-s)/2 := by
      intro he; apply hn; rw [hs]
      have he' := congrArg (fun t : ZMod p => t*2) he
      simp only [div_mul_cancel₀ _ hc] at he'
      have hzero : 2*s = 0 := by linear_combination he'
      rw [(mul_eq_zero.mp hzero).resolve_left hc,zero_mul]
    simpa [expected,h] using count_split d p hxy (from_square d p hc hs) e
  · have hn := (legendreSym.eq_neg_one_iff (p := p)).mp (ht.trans h)
    simpa [expected,h] using count_inert d p (no_root_of_nonsquare d p hn) e


theorem counts (d : Family) : StageTwoQuadraticFactor.Counts (K d) (char d) :=
  counts_of_local d (local_counts d)

theorem degree (d : Family) : Module.finrank ℚ (K d) = 2 := by
  apply (finrank_quotient_span_eq_natDegree (f := rep d)).trans
  rw [rep_eq, poly_degree]

theorem norm_char (d : Family) (r : ZMod (modulus d)) : ‖char d r‖ ≤ 1 := by
  change ‖(val d r:ℂ)‖ ≤ 1
  rcases values_three d r with h | h | h <;> simp [h]

end OMA.StageThreeExtraQuadratics

#print axioms OMA.StageThreeExtraQuadratics.counts
#print axioms OMA.StageThreeExtraQuadratics.degree
#print axioms OMA.StageThreeExtraQuadratics.norm_char
