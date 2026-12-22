import HROriginalKMClosedNilLaurentPolynomialCech
import HROriginalKMClosedVBranchRingSurjections

/-! Genuine Laurent reciprocal, and the isomorphism from the
ordinary Laurent ring to the native marked-projective overlap. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open Polynomial (C X)
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K]

theorem closedVReferenceInv_isUnit : IsUnit (closedVReferenceInv K) :=
  isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (closedVReference_mul_inv K))

private theorem closedVReferenceNegative_unit :
    IsUnit (closedVReferenceNegative K (X : Polynomial K)) := by
  rw [closedVReferenceNegative_X]
  exact closedVReferenceInv_isUnit K

def closedVReferenceInvert : ClosedVReferenceTorus K →+* ClosedVReferenceTorus K :=
  IsLocalization.Away.lift (g := closedVReferenceNegative K) X (closedVReferenceNegative_unit K)

theorem closedVReferenceInvert_read (P : Polynomial K) :
    closedVReferenceInvert K (closedVReferenceRead K P) = closedVReferenceNegative K P :=
  IsLocalization.Away.lift_eq (g := closedVReferenceNegative K) X (closedVReferenceNegative_unit K) P

theorem closedVReferenceInvert_scalar (a : K) :
    closedVReferenceInvert K (closedVReferenceRead K (C a)) = closedVReferenceRead K (C a) :=
  (closedVReferenceInvert_read K _).trans (closedVReferenceNegative_C K a)

theorem closedVReferenceInvert_coord :
    closedVReferenceInvert K (closedVReferenceCoord K) = closedVReferenceInv K :=
  (closedVReferenceInvert_read K _).trans (closedVReferenceNegative_X K)

theorem closedVReferenceInvert_inv :
    closedVReferenceInvert K (closedVReferenceInv K) = closedVReferenceCoord K := by
  have e := congrArg (closedVReferenceInvert K) (closedVReference_mul_inv K)
  rw [map_mul, map_one, closedVReferenceInvert_coord] at e
  exact (closedVReferenceInv_isUnit K).mul_left_cancel
    (e.trans (((mul_comm _ _).trans (closedVReference_mul_inv K)).symm))

private theorem closedVReferenceInvert_comp :
    (closedVReferenceInvert K).comp (closedVReferenceInvert K) = RingHom.id (ClosedVReferenceTorus K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : Polynomial K))
  apply Polynomial.ringHom_ext
  · intro a
    change closedVReferenceInvert K (closedVReferenceInvert K (closedVReferenceRead K (C a))) =
      closedVReferenceRead K (C a)
    rw [closedVReferenceInvert_scalar, closedVReferenceInvert_scalar]
  · change closedVReferenceInvert K (closedVReferenceInvert K (closedVReferenceCoord K)) =
      closedVReferenceCoord K
    rw [closedVReferenceInvert_coord, closedVReferenceInvert_inv]

theorem closedVReferenceInvert_surjective : Function.Surjective (closedVReferenceInvert K) := by
  intro x
  exact ⟨closedVReferenceInvert K x, DFunLike.congr_fun (closedVReferenceInvert_comp K) x⟩

private theorem closedOrdinaryLinePowers :
    (Submonoid.powers (X : Polynomial K)).map (closedOrdinaryPolynomialLineEquiv K).toMonoidHom =
      Submonoid.powers (lineX K) :=
  (Submonoid.map_powers _ _).trans (congrArg Submonoid.powers (closedOrdinaryPolynomialToLine_X K))

def closedOrdinaryLaurentLineEquiv : ClosedVReferenceTorus K ≃+* LineCommonRing K :=
  IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (X : Polynomial K)) (T := Submonoid.powers (lineX K))
    (ClosedVReferenceTorus K) (LineCommonRing K) (closedOrdinaryPolynomialLineEquiv K) (closedOrdinaryLinePowers K)

theorem closedOrdinaryLaurentLineEquiv_read : (closedOrdinaryLaurentLineEquiv K).toRingHom = closedOrdinaryLaurentToLine K := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : Polynomial K))
  apply RingHom.ext
  intro P
  change closedOrdinaryLaurentLineEquiv K (closedVReferenceRead K P) =
    closedOrdinaryLaurentToLine K (closedVReferenceRead K P)
  have h := IsLocalization.ringEquivOfRingEquiv_eq
    (M := Submonoid.powers (X : Polynomial K)) (T := Submonoid.powers (lineX K))
    (S := ClosedVReferenceTorus K) (Q := LineCommonRing K) (j := closedOrdinaryPolynomialLineEquiv K)
    (closedOrdinaryLinePowers K) P
  exact h.trans (DFunLike.congr_fun (closedOrdinaryLaurentToLine_pos K) P).symm

theorem closedOrdinaryLaurentToLine_surjective : Function.Surjective (closedOrdinaryLaurentToLine K) := by
  rw [← closedOrdinaryLaurentLineEquiv_read K]
  exact (closedOrdinaryLaurentLineEquiv K).surjective

#print axioms closedVReferenceInvert_read
#print axioms closedVReferenceInvert_surjective
#print axioms closedOrdinaryLaurentLineEquiv_read
#print axioms closedOrdinaryLaurentToLine_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
