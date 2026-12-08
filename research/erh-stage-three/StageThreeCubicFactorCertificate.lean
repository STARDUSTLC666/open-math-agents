import StageThreeCubicLocalCounts

/-! Certificate interface for explicit factorizations of the cubic models. -/
noncomputable section
namespace OMA.StageThreeCubicFactorCertificate

open Polynomial NumberField UniqueFactorizationMonoid
open StageThreeCoverage StageThreeFieldKernel
open StageThreeCubicSquarefreeOrders (K theta)
open StageThreeWeightedMultiset StageThreeCubicLocalCounts

/-- Repeated irreducible factors certify the normalized factor multiset.
Passing to its finite set below deliberately discards ramification multiplicity. -/
theorem normalizedFactors_eq (i : Fin 68) (p : ℕ) [Fact p.Prime]
    (s : Multiset Equation)
    (hirr : ∀ q ∈ s, Irreducible (q.poly (ZMod p)))
    (hprod : (s.map (fun q => q.poly (ZMod p))).prod = (model i).poly (ZMod p)) :
    normalizedFactors ((model i).poly (ZMod p)) = s.map (fun q => q.poly (ZMod p)) := by
  rw [← hprod, normalizedFactors_prod_eq]
  · rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro q _
    exact (q.monicDegree (ZMod p)).monic.normalize_eq_self
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
    exact hirr r hr

theorem monicFactorsMod_eq (i : Fin 68) (p : ℕ) [Fact p.Prime]
    (s : Multiset Equation)
    (hirr : ∀ q ∈ s, Irreducible (q.poly (ZMod p)))
    (hprod : (s.map (fun q => q.poly (ZMod p))).prod = (model i).poly (ZMod p)) :
    RingOfIntegers.monicFactorsMod (theta i) p =
      (s.map (fun q => q.poly (ZMod p))).toFinset := by
  rw [StageThreeCubicSquarefreeOrders.model_factors, normalizedFactors_eq i p s hirr hprod]

/-- A certified finite factor set labels the true primes above `p`. -/
def factorEquiv (i : Fin 68) (p : ℕ) [Fact p.Prime]
    (s : Multiset Equation)
    (hirr : ∀ q ∈ s, Irreducible (q.poly (ZMod p)))
    (hprod : (s.map (fun q => q.poly (ZMod p))).prod = (model i).poly (ZMod p)) :
    RingOfIntegers.monicFactorsMod (theta i) p ≃
      (s.map (fun q => q.poly (ZMod p))).toFinset :=
  Equiv.subtypeEquivRight fun q => by rw [monicFactorsMod_eq i p s hirr hprod]

theorem count_from_factors (i : Fin 68) (hi : 12 ≤ i.val) (p e : ℕ) [Fact p.Prime]
    (s : Multiset Equation)
    (hirr : ∀ q ∈ s, Irreducible (q.poly (ZMod p)))
    (hprod : (s.map (fun q => q.poly (ZMod p))).prod = (model i).poly (ZMod p)) :
    Nat.card (StageTwoIdealCount.Fiber (K i) (p^e)) =
      localCoeff (fun q : (s.map (fun q => q.poly (ZMod p))).toFinset => q.val.natDegree) e := by
  apply count_of_factor_labels i hi p e (factorEquiv i p s hirr hprod)
  intro q
  rfl

/-- Explicit distinct labels avoid evaluating polynomial equality inside
the coefficient computation. Only the small label type is enumerated. -/
def labelsEquiv (i : Fin 68) (p : ℕ) [Fact p.Prime]
    (s : Multiset Equation)
    (hirr : ∀ q ∈ s, Irreducible (q.poly (ZMod p)))
    (hprod : (s.map (fun q => q.poly (ZMod p))).prod = (model i).poly (ZMod p))
    {α : Type} (f : α → (ZMod p)[X]) (hinj : Function.Injective f)
    (hrange : ∀ g, g ∈ (s.map (fun q => q.poly (ZMod p))).toFinset ↔ ∃ a, f a = g) :
    α ≃ RingOfIntegers.monicFactorsMod (theta i) p := by
  let lift (a : α) : RingOfIntegers.monicFactorsMod (theta i) p :=
    ⟨f a, by rw [monicFactorsMod_eq i p s hirr hprod]; exact (hrange _).mpr ⟨a, rfl⟩⟩
  apply Equiv.ofBijective lift
  constructor
  · intro a b h
    exact hinj (congrArg Subtype.val h)
  · intro g
    have hg := (Finset.ext_iff.mp (monicFactorsMod_eq i p s hirr hprod) g.val).mp g.property
    obtain ⟨a, ha⟩ := (hrange _).mp hg
    exact ⟨a, Subtype.ext ha⟩

theorem count_from_labels (i : Fin 68) (hi : 12 ≤ i.val) (p e : ℕ) [Fact p.Prime]
    (s : Multiset Equation)
    (hirr : ∀ q ∈ s, Irreducible (q.poly (ZMod p)))
    (hprod : (s.map (fun q => q.poly (ZMod p))).prod = (model i).poly (ZMod p))
    {α : Type} [Fintype α] [DecidableEq α]
    (f : α → (ZMod p)[X]) (hinj : Function.Injective f)
    (hrange : ∀ g, g ∈ (s.map (fun q => q.poly (ZMod p))).toFinset ↔ ∃ a, f a = g) :
    Nat.card (StageTwoIdealCount.Fiber (K i) (p^e)) = localCoeff (fun a => (f a).natDegree) e := by
  let q := labelsEquiv i p s hirr hprod f hinj hrange
  apply count_of_factor_labels i hi p e q.symm
  intro a
  have h : f (q.symm a) = a.val := congrArg Subtype.val (q.apply_symm_apply a)
  exact congrArg Polynomial.natDegree h.symm

end OMA.StageThreeCubicFactorCertificate

#print axioms OMA.StageThreeCubicFactorCertificate.normalizedFactors_eq
#print axioms OMA.StageThreeCubicFactorCertificate.monicFactorsMod_eq
#print axioms OMA.StageThreeCubicFactorCertificate.count_from_factors
#print axioms OMA.StageThreeCubicFactorCertificate.count_from_labels
