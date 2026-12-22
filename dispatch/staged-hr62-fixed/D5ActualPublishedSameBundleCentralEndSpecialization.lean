import D5ActualPublishedCentralSameBundleFibre
import D5ActualPublishedCompletedCechFaces
import D5ActualPublishedCentralCechHZero
import D5ActualCechSameCoverMarkedTimeSpecialization

/-! At the actual original completed contraction, the chosen bundle
and its true t=0 pullback use one ordered six-atlas. The positive source
augmentation and the two time-regular slots are distinguished inputs;
the target equalizer and every ring face come from the actual model. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev nativeD5PublishedCompletedGammaForTimeCut :
    Local.BaseRing c →+* chartRing (⊤ : (publishedIndependentCompleted K c i hi).Opens) :=
  nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)

theorem nativeD5PublishedSameBundleCentralEndSpecialization
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (T' : (publishedCompletedCentralSurface K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (hT' : ∀ a, NativeActualTPointwiseSplit T' (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (η : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T T')
    (hη : ∀ (s : Finset (Fin 6)), s.Nonempty →
      η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (oldAug :
      let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
      let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
      let E := NativeActualCechEndSlot U T
      letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
      letI : ∀ s, Algebra (Local.BaseRing c) (E s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection U s) T
      let e := ((nativeD5PublishedCompletedCechFaces K c i hi T hT).nonemptyRestrictions α).asStrict.edges
      Augmented (nativeActualCechOriginalAugmentation T U α).toLinearMap (delta e 0)
        (fun n => delta e (n+1)))
    (regular :
      let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
      let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
      let E := NativeActualCechEndSlot U T
      letI : ∀ s, Module (Local.BaseRing c) (E s) := fun s =>
        (nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection U s) T).toModule
      Time.Regular (timeMap c).t (Slots E 1) ∧ Time.Regular (timeMap c).t (Slots E 2)) :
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
    ∃ cut : Time.MarkedSpecialization (Γ := End T) (Δ := End T') (timeMap c), ∀ x : End T,
      nativeActualCechOriginalAugmentation T' V β (cut.red x) =
        C.actualTimeCutZeroAlgHom P (nativeActualCechOriginalAugmentation T U α x) := by
  letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
  exact (nativeD5PublishedCentralSameBundleCech K c i hi T T' η hη).actualTimeCutMarkedSpecialization
    (nativeD5PublishedCompletedCechFaces K c i hi T hT)
    (nativeD5PublishedCentralInverseCechFaces K c i hi T' hT')
    (timeMap c) rfl
    (nativeD5PublishedCentralInverseCechCover K c i hi)
    (nativeD5PublishedCentralInverseZeroOverlap K c i hi T' hT') oldAug regular

#print axioms nativeD5PublishedSameBundleCentralEndSpecialization
end HigherReconstruction.D5ActualAffine
end
