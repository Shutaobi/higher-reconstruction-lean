import HROriginalKMMaximalPointAdicCompletionEquiv
import HROriginalKMD5ActualGeometricTensorResidueIdeal

/-! Literal geometric stalk form of the already proved A₁. The
same L-valued residue selects an actual point of the original
coefficient tensor. We first localize at that point, then complete
that local ring. The scalar is the literal L coefficient map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular
open scoped TensorProduct
universe u

section CanonicalLocalRead

variable {A : Type u} [CommRing A] (J : Ideal A) [J.IsMaximal]
local instance canonicalLocalRead_prime : J.IsPrime := (show J.IsMaximal from inferInstance).isPrime

private def maximalPointCanonicalLocalRead : A →+* MaximalPointLocalCompletion J :=
  let B := Localization.AtPrime J
  let m := IsLocalRing.maximalIdeal B
  let r : B →+* AdicCompletion m B := algebraMap B (AdicCompletion m B)
  r.comp (algebraMap A B)

private theorem maximalPointCanonicalLocalRead_commutes (a : A) :
    maximalPointAdicCompletionEquiv J (algebraMap A (AdicCompletion J A) a) =
      maximalPointCanonicalLocalRead J a :=
  maximalPointAdicCompletionEquiv_read J a

end CanonicalLocalRead

variable {K : Type u} [Field K] [CharZero K] (c : K) (L : Type u)
variable [Field L] [Algebra (Generic K) L]

abbrev OriginalD5ActualGeometricLocalCompletion :=
  letI := originalD5TargetGenericLocalAlgebra c
  letI := originalD5ActualGeometricTensorIdeal_isMaximal c L
  MaximalPointLocalCompletion (geometricLocalTensorIdeal (Generic K) L (OriginalD5TargetGenericLocal c))

def originalD5ActualGeometricLocalCompletionAlgebra :
    Algebra L (OriginalD5ActualGeometricLocalCompletion c L) := by
  letI := originalD5TargetGenericLocalAlgebra c
  let T := L ⊗[Generic K] OriginalD5TargetGenericLocal c
  let J : Ideal T := geometricLocalTensorIdeal (Generic K) L (OriginalD5TargetGenericLocal c)
  letI : J.IsMaximal := originalD5ActualGeometricTensorIdeal_isMaximal c L
  exact ((maximalPointCanonicalLocalRead J).comp (algebraMap L T)).toAlgebra

def originalD5ActualGeometricCompletion_localizedEquiv :
    letI := originalD5ActualGeometricAlgebra c L
    letI := originalD5ActualGeometricLocalCompletionAlgebra c L
    OriginalD5ActualGeometricCompletion c L ≃ₐ[L] OriginalD5ActualGeometricLocalCompletion c L := by
  letI := originalD5TargetGenericLocalAlgebra c
  letI := originalD5ActualGeometricAlgebra c L
  letI := originalD5ActualGeometricLocalCompletionAlgebra c L
  let T := L ⊗[Generic K] OriginalD5TargetGenericLocal c
  let J : Ideal T := geometricLocalTensorIdeal (Generic K) L (OriginalD5TargetGenericLocal c)
  letI : J.IsMaximal := originalD5ActualGeometricTensorIdeal_isMaximal c L
  refine { maximalPointAdicCompletionEquiv J with commutes' := ?_ }
  intro z
  change maximalPointAdicCompletionEquiv J
      (algebraMap T (AdicCompletion J T) (algebraMap L T z)) =
    maximalPointCanonicalLocalRead J (algebraMap L T z)
  exact maximalPointCanonicalLocalRead_commutes J (algebraMap L T z)

theorem originalD5ActualGeometricLocalizedStalk_A1
    (disk : D5FormalAmbientRegular_032C_0AFS.{u})
    (completedRegular : RegularLocalThreeCompletion_07NY_0C0S.{u})
    (quotientComplete : NoetherianLocalCompletionQuotient_00MA.{u})
    (geometricCompletion : NoetherianHypersurfaceGeometricCompletion_00M9_00MA.{u})
    (roots : ∀ z : L, ∃ w : L, w^2 = z) :
    letI := originalD5ActualGeometricLocalCompletionAlgebra c L
    Nonempty (OriginalD5ActualGeometricLocalCompletion c L ≃ₐ[L]
      completeAt (A₁ : Chart.Ring3 L)) := by
  letI := originalD5ActualGeometricAlgebra c L
  letI := originalD5ActualGeometricLocalCompletionAlgebra c L
  obtain ⟨e⟩ := originalD5ActualGeometricCompletion_A1 c L disk completedRegular quotientComplete
    geometricCompletion roots
  exact ⟨(originalD5ActualGeometricCompletion_localizedEquiv c L).symm.trans e⟩

#print axioms originalD5ActualGeometricCompletion_localizedEquiv
#print axioms originalD5ActualGeometricLocalizedStalk_A1
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
