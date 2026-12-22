import D5ActualPublishedCentralReducedMarkedColumn
import D5ActualCechCentralCutIntertwines
import D5ActualRelativeMarkedSummandAffineBaseChange

/-! The chosen completed cut on the original ordered six charts
carries every original idempotent through the actual singleton
relative section unit.  Its canonical reduced summand therefore
uses that same unit and those same scalar maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {T' : (publishedCompletedCentralSurface K c i hi).Modules}
variable (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
variable (η : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T T')
variable (hη : ∀ (s : Finset (Fin 6)), s.Nonempty →
  η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
variable (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T')

abbrev NativeD5PublishedCentralCutReadsOriginal :
    Prop :=
  let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let V := nativeActualInverseAtlas (publishedCompletedCentralSurface_toGraph K c i hi) U
  let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
  let β := nativeD5PublishedCentralGamma K c i hi
  letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
  letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
  letI : ∀ s, Algebra (Local.BaseRing c) (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection U s) T
  let C := nativeD5PublishedCentralSameBundleCech K c i hi T T' η hη
  let P := nativeD5PublishedCompletedCechFaces K c i hi T hT
  ∀ f : End T, nativeActualCechOriginalAugmentation T' V β (cut.red f) =
    C.actualTimeCutZeroAlgHom P (nativeActualCechOriginalAugmentation T U α f)

theorem nativeD5PublishedCentralCut_intertwines_mark
    (reads : NativeD5PublishedCentralCutReadsOriginal K c i hi hT η hη cut)
    (s : Intersection 6 0) (e : End T) :
    let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
    let β := nativeD5PublishedCentralGamma K c i hi
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
    letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
    η.IntertwinesOriginalMarkAt (e := e) (e' := cut.red e)
      (nativeActualCechZeroOpen (nativeD5PublishedCompletedOrderedAtlas K c i hi) s) := by
  let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let W := nativeActualCechZeroOpen U s
  let g := publishedCompletedCentralSurface_toGraph K c i hi
  let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
  let β := nativeD5PublishedCentralGamma K c i hi
  letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
  letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
  let C := nativeD5PublishedCentralSameBundleCech K c i hi T T' η hη
  let P := nativeD5PublishedCompletedCechFaces K c i hi T hT
  let hs := orderedCechIntersection_nonempty s
  change ∀ x : chartSections W T,
    evalLinear (g ⁻¹ᵁ W) T' (cut.red e) (η.nat.app (op W) x) =
      η.nat.app (op W) (evalLinear W T e x)
  intro x
  have hr (y : chartSections W T) :
      (C.pullSection s.val hs).sections y = η.nat.app (op W) y :=
    NativeActualCechPullbackData.ofAffineUnit_reads η hη
      (nativeD5PublishedCentralFaceRingSquare K c i hi) s.val hs y
  simpa only [hr] using C.actualTimeCutEndMap_intertwines_originalSection P cut.red reads s e x

theorem nativeD5PublishedCentralCut_markedSummand_isBaseChange
    (reads : NativeD5PublishedCentralCutReadsOriginal K c i hi hT η hη cut)
    (s : Intersection 6 0) (e : End T) (he : e * e = e)
    (P : NativeActualMarkedModuleSummand T e) :
    let Q := nativeD5PublishedCentralReducedMarkedSummand K c i hi cut e he
    (η.onOriginalMarkedSummand P Q).IsActualAffineBaseChange
      (nativeActualCechZeroOpen (nativeD5PublishedCompletedOrderedAtlas K c i hi) s) := by
  let W := nativeActualCechZeroOpen (nativeD5PublishedCompletedOrderedAtlas K c i hi) s
  let Q := nativeD5PublishedCentralReducedMarkedSummand K c i hi cut e he
  exact η.onOriginalMarkedSummand_isActualAffineBaseChange W P Q
    (hη s.val (orderedCechIntersection_nonempty s))
    (nativeD5PublishedCentralCut_intertwines_mark K c i hi hT η hη cut reads s e)

#print axioms nativeD5PublishedCentralCut_intertwines_mark
#print axioms nativeD5PublishedCentralCut_markedSummand_isBaseChange
end HigherReconstruction.D5ActualAffine
end
