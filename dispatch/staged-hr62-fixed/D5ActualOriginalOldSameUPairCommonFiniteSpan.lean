import D5ActualOriginalOldSameUFiniteGlobalGeneratorsOnAffine
import D5ActualOriginalOldSameUOrderedTopFaceAddEquiv

/-! One finite family of the genuine old global functionals works
on all the literal degree-one ordered faces, not a separate
family on each face. The geometric input is the named affine
application of global generation to the same U on each face. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

local instance (W : (independentOldRawScheme K).Opens) : CommRing (chartRing W) :=
  show CommRing ((independentOldRawScheme K).presheaf.obj (op W) : Type u) from inferInstance

abbrev nativeD5OriginalOldSameUPairWindow (s : Intersection 6 1) : (independentOldRawScheme K).Opens :=
  nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalCechWindow K ⊤ s.val)

theorem nativeD5OriginalOldSameU_pairCommonFiniteSpan
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))
    (gen : ∀ s : Intersection 6 1,
      let W := nativeD5OriginalOldSameUPairWindow K s
      Submodule.span (chartRing W) (Set.range (nativeActualFunctionalAt (T := U) W)) = ⊤) :
    ∃ (r : ℕ) (p : Fin r → (U ⟶ nativeStructureModule (independentOldRawScheme K))),
      ∀ s : Intersection 6 1,
        let W := nativeD5OriginalOldSameUPairWindow K s
        Submodule.span (chartRing W) (Set.range (fun i => nativeActualFunctionalAt W (p i))) = ⊤ := by
  classical
  let G := U ⟶ nativeStructureModule (independentOldRawScheme K)
  let w := nativeD5OriginalOldSameUPairWindow K
  have localGen (s : Intersection 6 1) :
      ∃ t : Finset G,
        Submodule.span (chartRing (w s))
          (nativeActualFunctionalAt (T := U) (w s) '' (t : Set G)) = ⊤ := by
    have hs : s.val.Nonempty := Finset.card_pos.mp (by rw [s.property]; exact Nat.succ_pos 1)
    have e : w s = nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s.val :=
      nativeD5OriginalOldSameUOrderedTopFace_open K s.val
    let P : NativeActualSpecOpenPresentation (w s) :=
      e.symm ▸ nativeD5OriginalOldSameUOrderedSixFaceSpec K s.val hs
    exact nativeD5OriginalOldSameU_finiteGlobalGenerators_onAffine K U localRetracts P (gen s)
  choose t ht using localGen
  let A : Finset G := (Finset.univ : Finset (Intersection 6 1)).biUnion t
  let e : ↥A ≃ Fin (Fintype.card (↥A)) := Fintype.equivFin (↥A)
  let p (i : Fin (Fintype.card (↥A))) : G := (e.symm i).val
  refine ⟨Fintype.card (↥A), p, ?_⟩
  intro s
  change Submodule.span (chartRing (w s))
    (Set.range (fun i => nativeActualFunctionalAt (w s) (p i))) = ⊤
  have hi : nativeActualFunctionalAt (T := U) (w s) '' (t s : Set G) ⊆
      Set.range (fun i => nativeActualFunctionalAt (w s) (p i)) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxA : x ∈ A := Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩
    let y : ↥A := ⟨x, hxA⟩
    refine ⟨e y, ?_⟩
    exact congrArg (fun z : ↥A => nativeActualFunctionalAt (w s) z.val) (e.symm_apply_apply y)
  apply top_unique
  calc
    ⊤ = Submodule.span (chartRing (w s))
      (nativeActualFunctionalAt (T := U) (w s) '' (t s : Set G)) := (ht s).symm
    _ ≤ _ := Submodule.span_mono hi

#print axioms nativeD5OriginalOldSameU_pairCommonFiniteSpan
end HigherReconstruction.D5ActualAffine
end
