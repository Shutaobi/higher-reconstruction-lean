import D5ActualPublishedCompletedCechFaces
import D5ActualCechOriginalOverlapFromPrincipalAtlas

/-! The actual same bundle on the genuine independent completion
uses its actual published pair chart, not a second chosen overlap. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
open HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedPairPrincipal HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5PublishedCompletedCechZeroOverlap
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (s t : Intersection 6 0) :
    NativeOriginalAtlasOverlapData T
      (nativeActualCechZeroOpen (nativeD5PublishedCompletedOrderedAtlas K c i hi) s)
      (nativeActualCechZeroOpen (nativeD5PublishedCompletedOrderedAtlas K c i hi) t) := by
  let R := fun a : Fin 6 => CommRingCat.of
    (secondCompletedArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex a)) i hi)
  let j : ∀ a : Fin 6, Spec (R a) ⟶ publishedIndependentCompleted K c i hi :=
    fun a => publishedCompletedSixIncl K c i hi (nativeD5SixChartIndex a)
  letI : ∀ a, IsOpenImmersion (j a) := fun a => publishedCompletedSixIncl_open K c i hi (nativeD5SixChartIndex a)
  exact nativeActualCechZeroOverlap_of_principalAtlas T (nativeD5PublishedCompletedOrderedAtlas K c i hi) R j
    (fun _ => rfl)
    (fun a b => originalSixCompletedPairFstDen K c (nativeD5SixChartIndex a) (nativeD5SixChartIndex b) i hi)
    (nativeD5PublishedCompletedOrderedPair_preimage K c i hi) hT s t

#print axioms nativeD5PublishedCompletedCechZeroOverlap
end HigherReconstruction.D5ActualAffine
end
