import HROriginalKMRegularRingSemantics
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Transport the actual prime chains and minimal cardinality of
generators, not an abstract regularity flag. This permits reading
regularity of recorded affine charts on the actual scheme stalk. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

private theorem primeChain_across (e : R ≃+* S) {n : ℕ} (h : PrimeChainOfLength R n) :
    PrimeChainOfLength S n := by
  obtain ⟨p, hp, hprime⟩ := h
  let E : Ideal R ≃o Ideal S := (Ideal.relIsoOfBijective e e.bijective).symm
  refine ⟨fun j => E (p j), E.strictMono.comp hp, ?_⟩
  intro j
  letI : (p j).IsPrime := hprime j
  change (Ideal.map e (p j)).IsPrime
  exact Ideal.map_isPrime_of_equiv e

private theorem krullExactly_across (e : R ≃+* S) {n : ℕ}
    (h : KrullDimensionExactly R n) : KrullDimensionExactly S n :=
  ⟨primeChain_across e h.1, fun m hm => h.2 m (primeChain_across e.symm hm)⟩

private theorem span_range_across (e : R ≃+* S) {n : ℕ} (a : Fin n → R) :
    Ideal.span (Set.range (fun j => e (a j))) = Ideal.map e (Ideal.span (Set.range a)) := by
  rw [Ideal.map_span]
  have h : Set.range (fun j => e (a j)) = e '' Set.range a := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨a j, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨j, rfl⟩, hj⟩
      exact ⟨j, hj⟩
  rw [h]

private theorem minimalGenerators_across (e : R ≃+* S) {I : Ideal R} {n : ℕ}
    (h : MinimalGeneratorCount I n) : MinimalGeneratorCount (Ideal.map e I) n := by
  obtain ⟨⟨a, ha⟩, hmin⟩ := h
  refine ⟨⟨fun j => e (a j), (span_range_across e a).trans (congrArg (Ideal.map e) ha)⟩, ?_⟩
  intro m b hb
  apply hmin m (fun j => e.symm (b j))
  calc
    Ideal.span (Set.range (fun j => e.symm (b j))) =
        Ideal.map e.symm (Ideal.span (Set.range b)) := span_range_across e.symm b
    _ = Ideal.map e.symm (Ideal.map e I) := congrArg (Ideal.map e.symm) hb
    _ = Ideal.comap e (Ideal.map e I) := Ideal.map_symm e
    _ = I := Ideal.comap_map_of_bijective e e.bijective

/-- Regularity of the local ring itself, with its actual unique maximal ideal. -/
def RegularLocalRingByDimension (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  IsNoetherianRing R ∧ ∃ n : ℕ,
    KrullDimensionExactly R n ∧ MinimalGeneratorCount (IsLocalRing.maximalIdeal R) n

theorem regularLocalRingByDimension_across [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S)
    (h : RegularLocalRingByDimension R) : RegularLocalRingByDimension S := by
  obtain ⟨hN, n, hdim, hgen⟩ := h
  letI : IsNoetherianRing R := hN
  have hm : Ideal.map e (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal S :=
    IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)
  exact ⟨isNoetherianRing_of_surjective R S e.toRingHom e.surjective, n,
    krullExactly_across e hdim, hm ▸ minimalGenerators_across e hgen⟩

theorem regularLocalRingByDimension_atPrime (p : Ideal R) [p.IsPrime] (h : RegularLocalAt p) :
    RegularLocalRingByDimension (Localization.AtPrime p) := by
  obtain ⟨hN, n, hdim, hgen⟩ := h
  have hm : primeLocalMaximal p = IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
    Localization.AtPrime.map_eq_maximalIdeal
  exact ⟨hN, n, hdim, hm ▸ hgen⟩

#print axioms regularLocalRingByDimension_across
#print axioms regularLocalRingByDimension_atPrime
end HigherReconstruction.D5Contact.HROriginalRegularitySemantics
