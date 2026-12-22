import D5ActualPublishedCompletedAtlasFromNative
import D5ActualAtlasFiniteIntersectionPreimage

/-! The actual published completed finite intersections are inverse
images along the literal scheme composite to the original native order.
Only the already checked scheme iso and native inverse charts are used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
open HROriginalKMSixCompletedGlued HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev nativeD5PublishedCompletedToOriginalSix :
    publishedIndependentCompleted K c i hi ⟶ literalSixChartScheme K :=
  (nativeToPublishedIndependentCompleted K c i hi).inv ≫
    (originalSixCompletedToArc K c i hi ≫ originalSixArcToOld K c)

theorem nativeD5PublishedCompletedOrderedAtlas_inverse_original (a : Fin 6) :
    nativeD5PublishedCompletedOrderedAtlas K c i hi a =
      nativeActualInverseAtlas (nativeD5PublishedCompletedToOriginalSix K c i hi)
        (nativeD5OriginalSixOrderedAtlas K) a :=
  (nativeD5PublishedCompletedAtlas_eq_inverseNative K c i hi a).trans
    (congrArg (fun W : (originalSixCompletedGlued K c i hi).Opens =>
        (nativeToPublishedIndependentCompleted K c i hi).inv ⁻¹ᵁ W)
      (nativeD5CompletedSixOrderedAtlas_inverse_twice K c i hi a))

theorem nativeD5PublishedCompletedOriginalFiniteFace_actualInverse (s : Finset (Fin 6)) :
    nativeD5PublishedCompletedToOriginalSix K c i hi ⁻¹ᵁ
      nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s =
      nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s :=
  (nativeAtlasFiniteIntersection_preimage (nativeD5PublishedCompletedToOriginalSix K c i hi)
    (nativeD5OriginalSixOrderedAtlas K) s).trans
    (congrArg (fun U : Fin 6 → (publishedIndependentCompleted K c i hi).Opens =>
        nativeAtlasFiniteIntersection U s)
      (funext (nativeD5PublishedCompletedOrderedAtlas_inverse_original K c i hi)).symm)

#print axioms nativeD5PublishedCompletedOrderedAtlas_inverse_original
#print axioms nativeD5PublishedCompletedOriginalFiniteFace_actualInverse
end HigherReconstruction.D5ActualAffine
end
