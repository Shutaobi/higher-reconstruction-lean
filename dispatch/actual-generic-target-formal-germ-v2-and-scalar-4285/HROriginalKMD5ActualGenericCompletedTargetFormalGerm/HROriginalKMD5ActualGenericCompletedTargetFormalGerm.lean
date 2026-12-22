import HROriginalKMD5GenericCompletedEquationIdeal
import HROriginalKMD5GenericLocalQuotientCoeff

/-! The actual m-adic completion of the original target stalk is
the prior explicit transverse hypersurface over the original
fraction field K((t)), preserving the exact coefficient field.
Geometric extension to a larger field is a separate completed
base-change step. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

def originalD5TargetGenericCompletedAlgebra :
    Algebra (Generic K) (OriginalD5TargetGenericCompleted c) :=
  ((algebraMap (OriginalD5TargetGenericLocal c) (OriginalD5TargetGenericCompleted c)).comp
    (originalD5TargetGenericCoeff c)).toAlgebra

theorem actualD5GenericCompletedTargetFormalGerm
    (disk : D5FormalAmbientRegular_032C_0AFS.{u})
    (completedRegular : RegularLocalThreeCompletion_07NY_0C0S.{u})
    (quotientComplete : NoetherianLocalCompletionQuotient_00MA.{u}) :
    letI := originalD5TargetGenericCompletedAlgebra c
    Nonempty (OriginalD5TargetGenericCompleted c ≃ₐ[Generic K]
      completeAt (germ (RingHom.id (Generic K)) c)) := by
  letI := originalD5TargetGenericCompletedAlgebra c
  obtain ⟨e, hC, hP⟩ := originalD5AmbientGenericCompletedMarkedEquiv c disk completedRegular
  obtain ⟨eT, heT⟩ := actualD5GenericCompletedTargetQuotient c disk quotientComplete
  let q := Ideal.quotientEquiv (originalD5GenericCompletedEquationIdeal c)
    (originalD5GenericModelEquationIdeal c) e.symm (originalD5GenericCompletedEquationIdeal_map c e hC hP)
  let t : completeAt (germ (RingHom.id (Generic K)) c) ≃+* OriginalD5TargetGenericCompleted c :=
    q.symm.trans eT
  have hcomm (z : Generic K) :
      t (algebraMap (Generic K) (completeAt (germ (RingHom.id (Generic K)) c)) z) =
        algebraMap (Generic K) (OriginalD5TargetGenericCompleted c) z := by
    change eT (q.symm (Ideal.Quotient.mk (originalD5GenericModelEquationIdeal c)
      (MvPowerSeries.C z))) = algebraMap (OriginalD5TargetGenericLocal c)
        (OriginalD5TargetGenericCompleted c) (originalD5TargetGenericCoeff c z)
    unfold q
    rw [Ideal.quotientEquiv_symm_mk]
    change eT (Ideal.Quotient.mk (originalD5GenericCompletedEquationIdeal c)
        (e (MvPowerSeries.C z))) = _
    rw [hC, heT, actualD5GenericLocalQuotientRead_coeff]
  let iso : completeAt (germ (RingHom.id (Generic K)) c) ≃ₐ[Generic K]
      OriginalD5TargetGenericCompleted c := { t with commutes' := hcomm }
  exact ⟨iso.symm⟩

#print axioms actualD5GenericCompletedTargetFormalGerm
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
