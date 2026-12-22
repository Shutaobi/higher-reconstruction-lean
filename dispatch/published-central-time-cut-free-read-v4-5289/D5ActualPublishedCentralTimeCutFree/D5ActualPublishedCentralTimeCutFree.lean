import D5ActualPublishedCentralReducedMarkedColumn
import D5ActualCechCentralCutProjector

/-! Read the original free projector under the actual marked time cut.
The only comparison premises are the two literal j/p affine section
squares and the read of the very chosen completed-to-central cut. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

variable {T : (publishedIndependentCompleted K c i hi).Modules} {T' : (publishedCompletedCentralSurface K c i hi).Modules}
variable (hT : ∀ a, NativeActualTPointwiseSplit T ((nativeD5PublishedCompletedOrderedAtlas K c i hi) a))
  (hT' : ∀ a, NativeActualTPointwiseSplit T' (nativeD5PublishedCentralOrderedAtlas K c i hi a))
  (η : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T T')
  (hη : ∀ (s : Finset (Fin 6)), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))

include hT' in
theorem nativeD5PublishedCentralTimeCut_reads_free
    (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T) (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
    (j' : nativeStructureModule (publishedCompletedCentralSurface K c i hi) ⟶ T') (p' : T' ⟶ nativeStructureModule (publishedCompletedCentralSurface K c i hi))
    (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T')
    (readJ : ∀ (s : Intersection 6 0) (r : chartRing (nativeActualCechZeroOpen (nativeD5PublishedCompletedOrderedAtlas K c i hi) s)),
      letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
      let W := nativeActualCechZeroOpen (nativeD5PublishedCompletedOrderedAtlas K c i hi) s
      let PU := ((nativeD5PublishedCentralSameBundleCech K c i hi T T' η hη)).pullSection s.val (orderedCechIntersection_nonempty s)
      j'.val.app (op ((publishedCompletedCentralSurface_toGraph K c i hi) ⁻¹ᵁ W)) ((((publishedCompletedCentralSurface_toGraph K c i hi)).app W).hom r) = PU.sections (j.val.app (op W) r))
    (readP : ∀ (s : Intersection 6 0) (x : chartSections (nativeActualCechZeroOpen (nativeD5PublishedCompletedOrderedAtlas K c i hi) s) T),
      letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
      let W := nativeActualCechZeroOpen (nativeD5PublishedCompletedOrderedAtlas K c i hi) s
      let PU := ((nativeD5PublishedCentralSameBundleCech K c i hi T T' η hη)).pullSection s.val (orderedCechIntersection_nonempty s)
      p'.val.app (op ((publishedCompletedCentralSurface_toGraph K c i hi) ⁻¹ᵁ W)) (PU.sections x) = (((publishedCompletedCentralSurface_toGraph K c i hi)).app W).hom (p.val.app (op W) x))
    (readCut :
      letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
      letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
      letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
      letI : ∀ s : Finset (Fin 6), Algebra (Local.BaseRing c) (NativeActualCechEndSlot (nativeD5PublishedCompletedOrderedAtlas K c i hi) T s) :=
        fun s => nativeActualEndOnOpenBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s) T
      ∀ x : End T, nativeActualCechOriginalAugmentation T' (nativeActualInverseAtlas (publishedCompletedCentralSurface_toGraph K c i hi) (nativeD5PublishedCompletedOrderedAtlas K c i hi)) (nativeD5PublishedCentralGamma K c i hi) (cut.red x) =
        ((nativeD5PublishedCentralSameBundleCech K c i hi T T' η hη)).actualTimeCutZeroAlgHom (nativeD5PublishedCompletedCechFaces K c i hi T hT) (nativeActualCechOriginalAugmentation T (nativeD5PublishedCompletedOrderedAtlas K c i hi) (nativeD5PublishedCompletedGammaForTimeCut K c i hi) x)) :
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
    letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
    cut.red (End.of (p ≫ j)) = End.of (p' ≫ j') := by
  letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
  letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
  exact ((nativeD5PublishedCentralSameBundleCech K c i hi T T' η hη)).actualTimeCutEndMap_reads_originalProjector (nativeD5PublishedCompletedCechFaces K c i hi T hT)
    j p (p ≫ j) j' p' (p' ≫ j') rfl rfl readJ readP
    (nativeD5PublishedCentralInverseCechFaces K c i hi T' hT')
    (nativeD5PublishedCentralInverseCechCover K c i hi)
    (nativeD5PublishedCentralInverseZeroOverlap K c i hi T' hT') cut.red readCut

#print axioms nativeD5PublishedCentralTimeCut_reads_free
end HigherReconstruction.D5ActualAffine
end
