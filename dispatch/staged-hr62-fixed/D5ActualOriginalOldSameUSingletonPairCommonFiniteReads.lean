import D5ActualOriginalOldSameUNonemptyCommonFiniteReads

/-! One common family on the exact old singleton and pair opens.
The singleton identity is a literal operation on the original Fin6
windows, so the family used for epi and the pair-lift can be the same. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

local instance (W : (independentOldRawScheme K).Opens) : CommRing (chartRing W) :=
  show CommRing ((independentOldRawScheme K).presheaf.obj (op W) : Type u) from inferInstance

theorem nativeD5OriginalOldSameUNonemptyWindow_singleton (i : Fin 6) :
    nativeD5OriginalOldSameUNonemptyWindow K ⟨{i}, Finset.singleton_nonempty i⟩ =
      nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalSixOrderedAtlas K i) := by
  change nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalCechWindow K ⊤ {i}) = _
  simp only [nativeD5OriginalCechWindow, top_inf_eq, nativeAtlasFiniteIntersection, Finset.inf_singleton]

theorem nativeD5OriginalOldSameU_commonFiniteSingletonPairReads
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))
    (gen : ∀ s : NativeD5OriginalOldSameUNonemptyFaces,
      let W := nativeD5OriginalOldSameUNonemptyWindow K s
      Submodule.span (chartRing W) (Set.range (nativeActualFunctionalAt (T := U) W)) = ⊤) :
    ∃ (r : ℕ) (p : Fin r → (U ⟶ nativeStructureModule (independentOldRawScheme K))),
      (∀ i : Fin 6,
        let W := nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalSixOrderedAtlas K i)
        ∀ l : chartSections W U →ₗ[chartRing W] chartRing W,
          ∃ a : Fin r → chartRing W, ∀ x : chartSections W U,
            l x = ∑ j, a j * nativeActualFunctionalAt W (p j) x) ∧
      (∀ s : Intersection 6 1,
        let W := nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalCechWindow K ⊤ s.val)
        ∀ l : chartSections W U →ₗ[chartRing W] chartRing W,
          ∃ a : Fin r → chartRing W, ∀ x : chartSections W U,
            l x = ∑ j, a j * nativeActualFunctionalAt W (p j) x) := by
  obtain ⟨r, p, hp⟩ := nativeD5OriginalOldSameU_nonemptyCommonFiniteReads K U localRetracts gen
  let P (W : (independentOldRawScheme K).Opens) : Prop :=
    ∀ l : chartSections W U →ₗ[chartRing W] chartRing W,
      ∃ a : Fin r → chartRing W, ∀ x : chartSections W U,
        l x = ∑ j, a j * nativeActualFunctionalAt W (p j) x
  refine ⟨r,p,?_⟩
  constructor
  · intro i
    exact (congrArg P (nativeD5OriginalOldSameUNonemptyWindow_singleton K i)).mp
      (hp ⟨{i}, Finset.singleton_nonempty i⟩)
  · intro s
    have h : s.val.Nonempty := Finset.card_pos.mp
      (by simpa only [s.property] using (by decide : 0 < (1 : ℕ) + 1))
    exact hp ⟨s.val,h⟩

#print axioms nativeD5OriginalOldSameUNonemptyWindow_singleton
#print axioms nativeD5OriginalOldSameU_commonFiniteSingletonPairReads
end HigherReconstruction.D5ActualAffine
end
