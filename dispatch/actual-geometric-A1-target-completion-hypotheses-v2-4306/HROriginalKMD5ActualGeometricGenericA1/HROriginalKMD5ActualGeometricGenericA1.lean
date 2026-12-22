import HROriginalKMD5GenericGeometricCompletionSemantics
import HROriginalKMD5ActualGenericCompletedTargetFormalGerm
import HROriginalKMD5GenericGermScalarExtension

/-! The geometric completed local ring of the *original* target
at its generic singular section. Its ideal, target localization,
and K((t))-action are inherited from the exact original maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

def originalD5TargetGenericLocalAlgebra :
    Algebra (Generic K) (OriginalD5TargetGenericLocal c) :=
  (originalD5TargetGenericCoeff c).toAlgebra

theorem originalD5TargetGenericLocal_noetherian
    (disk : D5FormalAmbientRegular_032C_0AFS.{u}) :
    IsNoetherianRing (OriginalD5TargetGenericLocal c) := by
  letI := (originalD5AmbientGenericLocal_regular_dimension c disk).1
  exact isNoetherianRing_of_surjective (OriginalD5AmbientGenericLocal c)
    (OriginalD5TargetGenericLocal c) (actualD5GenericLocalQuotientRead c)
    (actualD5GenericLocalQuotientRead_surjective c)

variable (L : Type u) [Field L] [Algebra (Generic K) L]

abbrev OriginalD5ActualGeometricCompletion :=
  letI := originalD5TargetGenericLocalAlgebra c
  GeometricLocalCompletion (Generic K) L (OriginalD5TargetGenericLocal c)

def originalD5ActualGeometricAlgebra :
    Algebra L (OriginalD5ActualGeometricCompletion c L) := by
  letI := originalD5TargetGenericLocalAlgebra c
  exact geometricLocalCompletionAlgebra (Generic K) L (OriginalD5TargetGenericLocal c)

theorem originalD5ActualGeometricCompletion_germ
    (disk : D5FormalAmbientRegular_032C_0AFS.{u})
    (completedRegular : RegularLocalThreeCompletion_07NY_0C0S.{u})
    (quotientComplete : NoetherianLocalCompletionQuotient_00MA.{u})
    (geometricCompletion : NoetherianHypersurfaceGeometricCompletion_00M9_00MA.{u}) :
    letI := originalD5ActualGeometricAlgebra c L
    Nonempty (OriginalD5ActualGeometricCompletion c L ≃ₐ[L]
      completeAt (germ (algebraMap (Generic K) L) c)) := by
  letI := originalD5TargetGenericLocalAlgebra c
  letI := originalD5ActualGeometricAlgebra c L
  have h := geometricCompletion (Generic K) L (OriginalD5TargetGenericLocal c)
    (germ (RingHom.id (Generic K)) c) (originalD5TargetGenericLocal_noetherian c disk)
    (originalD5GenericGerm_constantCoeff (RingHom.id (Generic K)) c)
    (actualD5GenericCompletedTargetFormalGerm c disk completedRegular quotientComplete)
  rw [originalD5GenericGerm_map (algebraMap (Generic K) L) c disk completedRegular] at h
  exact h

/-- Over a geometric coefficient field (for example an algebraic closure),
the actual completed generic singularity is of type A₁. The existence
of square roots in L is the only field extension input at this final step. -/
theorem originalD5ActualGeometricCompletion_A1
    (disk : D5FormalAmbientRegular_032C_0AFS.{u})
    (completedRegular : RegularLocalThreeCompletion_07NY_0C0S.{u})
    (quotientComplete : NoetherianLocalCompletionQuotient_00MA.{u})
    (geometricCompletion : NoetherianHypersurfaceGeometricCompletion_00M9_00MA.{u})
    (roots : ∀ z : L, ∃ w : L, w^2 = z) :
    letI := originalD5ActualGeometricAlgebra c L
    Nonempty (OriginalD5ActualGeometricCompletion c L ≃ₐ[L]
      completeAt (A₁ : Chart.Ring3 L)) := by
  letI := originalD5ActualGeometricAlgebra c L
  obtain ⟨e⟩ := originalD5ActualGeometricCompletion_germ c L disk completedRegular quotientComplete
    geometricCompletion
  obtain ⟨f⟩ := transverse (algebraMap (Generic K) L) c roots
  exact ⟨e.trans f⟩

#print axioms originalD5TargetGenericLocal_noetherian
#print axioms originalD5ActualGeometricCompletion_germ
#print axioms originalD5ActualGeometricCompletion_A1
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
