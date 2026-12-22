import D5ActualPublishedCompletedIsoCechFixture
import D5ActualBundleTransportEndContractionScalar

/-! Use only the verified scheme isomorphism over the same completed
contraction, on the actual published bundle and its literal native image. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalKMSixCompletedContraction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev nativeD5CompletedNativeEndAlgebra (T : (publishedIndependentCompleted K c i hi).Modules) :
    Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) :=
  nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom
    (originalSixCompletedContraction K c i hi)) (nativeD5PublishedBundleAsNative K c i hi T)

def nativeD5PublishedEndAsNativeAlgEquiv (T : (publishedIndependentCompleted K c i hi).Modules) :
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra
      (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) T
    letI : Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) :=
      nativeD5CompletedNativeEndAlgebra K c i hi T
    End T ≃ₐ[Local.BaseRing c] End (nativeD5PublishedBundleAsNative K c i hi T) :=
  nativeActualTransportEndAlgEquivAlongContraction
    (R := CommRingCat.of (Local.BaseRing c))
    (nativeToPublishedIndependentCompleted K c i hi) T
    (originalSixCompletedContraction K c i hi) (publishedIndependentCompletedContraction K c i hi)
    (nativeD5PublishedCompletedInverseIso_overContraction K c i hi)

theorem nativeD5PublishedEndAsNativeAlgEquiv_reads
    (T : (publishedIndependentCompleted K c i hi).Modules) (x : End T) :
    nativeD5PublishedEndAsNativeAlgEquiv K c i hi T x =
      (nativeActualBundleTransportAlongIso (nativeToPublishedIndependentCompleted K c i hi)).map x :=
  rfl

#print axioms nativeD5PublishedEndAsNativeAlgEquiv
#print axioms nativeD5PublishedEndAsNativeAlgEquiv_reads
end HigherReconstruction.D5ActualAffine
end
