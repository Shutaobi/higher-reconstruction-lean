import D5ActualPublishedCentralTimeCutFree
import D5ActualPublishedCentralCutMarkedBaseChange
import D5ActualRelativePullOriginalFreeSplit

/-! The original actual t=0 cut reads the original free mark on the
same canonical pullback of T. Its local j'/p' readings are supplied
by the actual pullback unit, rather than by a chosen second split. -/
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
variable (hT' : ∀ a, NativeActualTPointwiseSplit T' (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (η : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T T')
variable (hη : ∀ (s : Finset (Fin 6)), s.Nonempty →
  η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
variable (hCanonical : η.IsCanonicalPullbackUnit)
variable (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T')

include hT' in
theorem nativeD5PublishedCentralTimeCut_reads_pulledFree
    (reads : NativeD5PublishedCentralCutReadsOriginal K c i hi hT η hη cut)
    (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
    (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi)) :
    letI : Algebra (Local.BaseRing c) (End T) :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
    letI : Algebra (centralRing K) (End T') :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
    cut.red (End.of (p ≫ j)) =
      End.of (η.pullOriginalFreeProjection hCanonical p ≫ η.pullOriginalFreeInclusion j) := by
  letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
  let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let X₀ := publishedIndependentCompleted K c i hi
  let C := nativeD5PublishedCentralSameBundleCech K c i hi T T' η hη
  have section_read (s : Intersection 6 0) (x : chartSections (nativeActualCechZeroOpen U s) T) :
      (C.pullSection s.val (orderedCechIntersection_nonempty s)).sections x =
        η.nat.app (op (nativeActualCechZeroOpen U s)) x :=
    NativeActualCechPullbackData.ofAffineUnit_reads η hη
      (nativeD5PublishedCentralFaceRingSquare K c i hi) s.val (orderedCechIntersection_nonempty s) x
  refine nativeD5PublishedCentralTimeCut_reads_free K c i hi (hT := hT) (hT' := hT')
    (η := η) (hη := hη) j p (η.pullOriginalFreeInclusion j) (η.pullOriginalFreeProjection hCanonical p)
    cut ?_ ?_ reads
  · intro s r
    let W : X₀.Opens := nativeActualCechZeroOpen U s
    exact (η.pullOriginalFreeInclusion_reads j W r).trans (section_read s (j.val.app (op W) r)).symm
  · intro s x
    let W : X₀.Opens := nativeActualCechZeroOpen U s
    let P := (η.pullOriginalFreeProjection hCanonical p).val.app (op ((publishedCompletedCentralSurface_toGraph K c i hi) ⁻¹ᵁ W))
    exact (congrArg (fun z => P z) (section_read s x)).trans
      (η.pullOriginalFreeProjection_reads hCanonical p W x)

#print axioms nativeD5PublishedCentralTimeCut_reads_pulledFree
end HigherReconstruction.D5ActualAffine
end
