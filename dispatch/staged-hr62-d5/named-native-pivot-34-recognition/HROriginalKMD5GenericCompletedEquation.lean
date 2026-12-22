import HROriginalKMD5GenericAmbientCompletedMarked
import HROriginalKMD5GenericCenteredEquation

/-! The literal original equation read through the completion at the
generic singular axis is precisely the previously-normalized germ,
using the prescribed coefficient field and centered parameters. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] (c : K)

def originalD5AmbientGenericCompletionRead : S K →+* OriginalD5AmbientGenericCompleted c :=
  (algebraMap (OriginalD5AmbientGenericLocal c) (OriginalD5AmbientGenericCompleted c)).comp
    (algebraMap (S K) (OriginalD5AmbientGenericLocal c))

variable [CharZero K]

theorem originalD5AmbientGenericCompletedEquation
    (e : Chart.Ring3 (Generic K) ≃+* OriginalD5AmbientGenericCompleted c)
    (hC : ∀ k : Generic K, e (MvPowerSeries.C k) = algebraMap
      (OriginalD5AmbientGenericLocal c) _ (originalD5AmbientGenericCoeff c k))
    (hP : ∀ j : Chart.Axis, e (MvPowerSeries.X j) = algebraMap
      (OriginalD5AmbientGenericLocal c) _ (originalD5AmbientGenericParameters c j)) :
    e.symm (originalD5AmbientGenericCompletionRead c (H_c c)) =
      germ (RingHom.id (Generic K)) c := by
  let f : S K →+* Chart.Ring3 (Generic K) :=
    e.symm.toRingHom.comp (originalD5AmbientGenericCompletionRead c)
  change f (H_c c) = germ (RingHom.id (Generic K)) c
  have param (j : Chart.Axis) : e.symm (algebraMap
      (OriginalD5AmbientGenericLocal c) (OriginalD5AmbientGenericCompleted c)
      (originalD5AmbientGenericParameters c j)) = MvPowerSeries.X j :=
    (congrArg e.symm (hP j).symm).trans (e.symm_apply_apply _)
  refine originalD5TranslatedGerm_eq_from_centeredReads (RingHom.id (Generic K)) c f
    ?_ (param Chart.Axis.x) (param Chart.Axis.u) (param Chart.Axis.z)
  intro a
  change e.symm (originalD5AmbientGenericCompletionRead c (Section.axis a)) =
    MvPowerSeries.C (algebraMap (Base K) (Generic K) a)
  apply e.injective
  rw [e.apply_symm_apply, hC]
  exact congrArg (algebraMap (OriginalD5AmbientGenericLocal c) (OriginalD5AmbientGenericCompleted c))
    (originalD5AmbientGenericCoeff_read c a).symm

#print axioms originalD5AmbientGenericCompletedEquation
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
