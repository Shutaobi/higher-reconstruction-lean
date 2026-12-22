import D5ActualCechCentralCutProjectionGlobal
import D5ActualPublishedCentralSameBundleFibre
import D5ActualPublishedCentralCechHZero
import D5ActualPublishedCompletedCechFaces

/-! At the actual independent time-zero surface, the target O
summand is constructed from the old one. Its projector is the image
under the actual global End reduction, with no supplied target p′. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCentralCut_glues_original_O_split
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (T' : (publishedCompletedCentralSurface K c i hi).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (point' : ∀ a, NativeActualTPointwiseSplit T' (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (η : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T T')
    (hη : ∀ (s : Finset (Fin 6)), s.Nonempty →
      η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (red : End T → End T')
    (reads :
      let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
      let V := nativeActualInverseAtlas (publishedCompletedCentralSurface_toGraph K c i hi) U
      let α := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
      let β := nativeD5PublishedCentralGamma K c i hi
      letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
      letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
      letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
      letI : ∀ s, Algebra (Local.BaseRing c) (NativeActualCechEndSlot U T s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection U s) T
      let C := nativeD5PublishedCentralSameBundleCech K c i hi T T' η hη
      let P := nativeD5PublishedCompletedCechFaces K c i hi T point
      ∀ x, nativeActualCechOriginalAugmentation T' V β (red x) =
        C.actualTimeCutZeroAlgHom P (nativeActualCechOriginalAugmentation T U α x))
    (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
    (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
    (oldSplit : j ≫ p = 𝟙 (nativeStructureModule (publishedIndependentCompleted K c i hi))) :
    ∃ p' : T' ⟶ nativeStructureModule (publishedCompletedCentralSurface K c i hi),
      η.pulledUnitInclusion j ≫ p' = 𝟙 (nativeStructureModule (publishedCompletedCentralSurface K c i hi)) ∧
      p' ≫ η.pulledUnitInclusion j = red (p ≫ j) := by
  letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
  let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let V := nativeActualInverseAtlas (publishedCompletedCentralSurface_toGraph K c i hi) U
  let a (s : Intersection 6 0) : Fin 6 := (Finset.card_eq_one.mp s.property).choose
  have sRead (s : Intersection 6 0) : s = nativeActualCechZeroSlot (a s) :=
    Subtype.ext (Finset.card_eq_one.mp s.property).choose_spec
  let R (s : Intersection 6 0) := nativeD5PublishedCentralChartObject K c i hi (a s)
  let κ (s : Intersection 6 0) : Spec (R s) ⟶ publishedCompletedCentralSurface K c i hi :=
    nativeD5PublishedCentralChartIncl K c i hi (a s)
  letI : ∀ s, IsOpenImmersion (κ s) := fun s => nativeD5PublishedCentralChartIncl_open K c i hi (a s)
  have realOpen (s : Intersection 6 0) : nativeActualCechZeroOpen V s = (κ s).opensRange :=
    (congrArg (nativeActualCechZeroOpen V) (sRead s)).trans
      ((nativeActualCechZeroOpen_mk V (a s)).trans (nativeD5PublishedCentralOrderedAtlas_inverse K c i hi (a s)).symm)
  exact actualCut_pulledOriginalProjector_glues_same_split η hη (nativeD5PublishedCentralFaceRingSquare K c i hi)
    (nativeD5PublishedCompletedCechFaces K c i hi T point) red reads
    (nativeD5PublishedCentralInverseCechCover K c i hi) κ realOpen (fun s => point' (a s)) j p oldSplit

#print axioms nativeD5PublishedCentralCut_glues_original_O_split
end HigherReconstruction.D5ActualAffine
end
