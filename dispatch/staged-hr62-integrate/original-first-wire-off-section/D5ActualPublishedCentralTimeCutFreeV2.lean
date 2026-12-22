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
local notation "Xc" => publishedIndependentCompleted K c i hi
local notation "Yc" => publishedCompletedCentralSurface K c i hi
local notation "g₀" => publishedCompletedCentralSurface_toGraph K c i hi
local notation "U₀" => nativeD5PublishedCompletedOrderedAtlas K c i hi
local notation "V₀" => nativeActualInverseAtlas g₀ U₀
local notation "a₀" => nativeD5PublishedCompletedGammaForTimeCut K c i hi
local notation "b₀" => nativeD5PublishedCentralGamma K c i hi

variable {T : (Xc).Modules} {T' : (Yc).Modules}
variable (hT : ∀ a, NativeActualTPointwiseSplit T (U₀ a))
  (hT' : ∀ a, NativeActualTPointwiseSplit T' (nativeD5PublishedCentralOrderedAtlas K c i hi a))
  (η : NativeActualRelativeSectionUnit g₀ T T')
  (hη : ∀ (s : Finset (Fin 6)), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection U₀ s))
local notation "C₀" => nativeD5PublishedCentralSameBundleCech K c i hi T T' η hη
local notation "P₀" => nativeD5PublishedCompletedCechFaces K c i hi T hT

theorem nativeD5PublishedCentralTimeCut_reads_free
    (j : nativeStructureModule Xc ⟶ T) (p : T ⟶ nativeStructureModule Xc)
    (j' : nativeStructureModule Yc ⟶ T') (p' : T' ⟶ nativeStructureModule Yc)
    (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T')
    (readJ : ∀ (s : Intersection 6 0) (r : chartRing (nativeActualCechZeroOpen U₀ s)),
      let W := nativeActualCechZeroOpen U₀ s
      let PU := (C₀).pullSection s.val (orderedCechIntersection_nonempty s)
      j'.val.app (op (g₀ ⁻¹ᵁ W)) (((g₀).app W).hom r) = PU.sections (j.val.app (op W) r))
    (readP : ∀ (s : Intersection 6 0) (x : chartSections (nativeActualCechZeroOpen U₀ s) T),
      let W := nativeActualCechZeroOpen U₀ s
      let PU := (C₀).pullSection s.val (orderedCechIntersection_nonempty s)
      p'.val.app (op (g₀ ⁻¹ᵁ W)) (PU.sections x) = ((g₀).app W).hom (p.val.app (op W) x))
    (readCut :
      letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
      letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a₀ T
      letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra b₀ T'
      letI : ∀ s : Finset (Fin 6), Algebra (Local.BaseRing c) (NativeActualCechEndSlot U₀ T s) :=
        fun s => nativeActualEndOnOpenBaseAlgebra a₀ (nativeAtlasFiniteIntersection U₀ s) T
      ∀ x : End T, nativeActualCechOriginalAugmentation T' V₀ b₀ (cut.red x) =
        (C₀).actualTimeCutZeroAlgHom P₀ (nativeActualCechOriginalAugmentation T U₀ a₀ x)) :
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a₀ T
    letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra b₀ T'
    cut.red (End.of (p ≫ j)) = End.of (p' ≫ j') := by
  letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a₀ T
  letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra b₀ T'
  exact (C₀).actualTimeCutEndMap_reads_originalProjector P₀
    j p (p ≫ j) j' p' (p' ≫ j') rfl rfl readJ readP
    (nativeD5PublishedCentralInverseCechFaces K c i hi T' hT')
    (nativeD5PublishedCentralInverseCechCover K c i hi)
    (nativeD5PublishedCentralInverseZeroOverlap K c i hi T' hT') cut.red readCut

#print axioms nativeD5PublishedCentralTimeCut_reads_free
end HigherReconstruction.D5ActualAffine
end
