import D5ActualPublishedCompletedPrincipalPreimage
import D5ActualCechOriginalFacesFromPrincipalAtlas

/-! Before the central cut, take the actual same chosen bundle on the
independently published completed resolution. Each localized face is
an honest restriction on the original six chart order. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
open HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedPairPrincipal HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5PublishedCompletedCechFaces
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a)) :
    NativeActualCechLocalizedFaces (nativeD5PublishedCompletedOrderedAtlas K c i hi) T := by
  let R := fun a : Fin 6 => CommRingCat.of
    (secondCompletedArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex a)) i hi)
  let j : ∀ a : Fin 6, Spec (R a) ⟶ publishedIndependentCompleted K c i hi :=
    fun a => publishedCompletedSixIncl K c i hi (nativeD5SixChartIndex a)
  letI : ∀ a, IsOpenImmersion (j a) := fun a => publishedCompletedSixIncl_open K c i hi (nativeD5SixChartIndex a)
  exact nativeActualCechLocalizedFaces_of_principalAtlas T (nativeD5PublishedCompletedOrderedAtlas K c i hi) R j
    (fun _ => rfl)
    (fun a b => originalSixCompletedPairFstDen K c (nativeD5SixChartIndex a) (nativeD5SixChartIndex b) i hi)
    (nativeD5PublishedCompletedOrderedPair_preimage K c i hi) hT

#print axioms nativeD5PublishedCompletedCechFaces
end HigherReconstruction.D5ActualAffine
end
