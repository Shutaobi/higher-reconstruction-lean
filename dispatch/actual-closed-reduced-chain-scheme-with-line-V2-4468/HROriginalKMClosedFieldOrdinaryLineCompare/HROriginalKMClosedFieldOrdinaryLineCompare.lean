import HROriginalKMMarkedP1Native
import HROriginalKMClosedNilLaurentPolynomialCech

/-! Compare the ordinary polynomial/ordinary Laurent reads used
in the closed-fibre arithmetic with the exact marked native P¹
charts. Both directions of the common coefficient read are explicit. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open Polynomial (C X)
universe u
variable (K : Type u) [Field K]

def closedOrdinaryPolynomialToLine : Polynomial K →+* LineAffineRing K :=
  Polynomial.eval₂RingHom MvPolynomial.C (lineX K)

theorem closedOrdinaryPolynomialToLine_C (a : K) :
    closedOrdinaryPolynomialToLine K (C a) = MvPolynomial.C a := by
  simp only [closedOrdinaryPolynomialToLine, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

theorem closedOrdinaryPolynomialToLine_X :
    closedOrdinaryPolynomialToLine K X = lineX K := by
  simp only [closedOrdinaryPolynomialToLine, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private def closedOrdinaryLaurentToLineRing : Polynomial K →+* LineCommonRing K :=
  (lineCommonRead K).comp (closedOrdinaryPolynomialToLine K)

private theorem closedOrdinaryLaurentToLineRing_unit : IsUnit (closedOrdinaryLaurentToLineRing K X) := by
  change IsUnit (lineCommonRead K (closedOrdinaryPolynomialToLine K X))
  rw [closedOrdinaryPolynomialToLine_X]
  exact IsLocalization.Away.algebraMap_isUnit (S := LineCommonRing K) (lineX K)

def closedOrdinaryLaurentToLine : ClosedVReferenceTorus K →+* LineCommonRing K :=
  IsLocalization.Away.lift (g := closedOrdinaryLaurentToLineRing K) X (closedOrdinaryLaurentToLineRing_unit K)

theorem closedOrdinaryLaurentToLine_pos :
    (closedOrdinaryLaurentToLine K).comp (closedVReferenceRead K) =
      (lineCommonRead K).comp (closedOrdinaryPolynomialToLine K) := by
  apply RingHom.ext
  intro P
  change IsLocalization.Away.lift (S := ClosedVReferenceTorus K) (g := closedOrdinaryLaurentToLineRing K)
    (X : Polynomial K) (closedOrdinaryLaurentToLineRing_unit K)
    (algebraMap (Polynomial K) (ClosedVReferenceTorus K) P) = closedOrdinaryLaurentToLineRing K P
  exact IsLocalization.Away.lift_eq (S := ClosedVReferenceTorus K) (g := closedOrdinaryLaurentToLineRing K)
    (X : Polynomial K) (closedOrdinaryLaurentToLineRing_unit K) P

private theorem closedOrdinaryLaurentToLine_X :
    closedOrdinaryLaurentToLine K (closedVReferenceCoord K) = lineCommonRead K (lineX K) := by
  exact (DFunLike.congr_fun (closedOrdinaryLaurentToLine_pos K) X).trans
    (congrArg (lineCommonRead K) (closedOrdinaryPolynomialToLine_X K))

private theorem closedOrdinaryLaurentToLine_inv :
    closedOrdinaryLaurentToLine K (closedVReferenceInv K) = lineCommonInv K := by
  let f := closedOrdinaryLaurentToLine K
  have h := congrArg f (closedVReference_mul_inv K)
  rw [f.map_mul, f.map_one] at h
  change closedOrdinaryLaurentToLine K (closedVReferenceCoord K) * f (closedVReferenceInv K) = 1 at h
  rw [closedOrdinaryLaurentToLine_X] at h
  exact (IsLocalization.Away.algebraMap_isUnit (S := LineCommonRing K) (lineX K)).mul_left_cancel
    (h.trans (lineCommon_mul_inv K).symm)

theorem closedOrdinaryLaurentToLine_neg :
    (closedOrdinaryLaurentToLine K).comp (closedVReferenceNegative K) =
      (lineOtherRead K).comp (closedOrdinaryPolynomialToLine K) := by
  apply Polynomial.ringHom_ext
  · intro a
    change closedOrdinaryLaurentToLine K (closedVReferenceNegative K (C a)) =
      lineOtherRead K (closedOrdinaryPolynomialToLine K (C a))
    rw [closedVReferenceNegative_C, closedOrdinaryPolynomialToLine_C, lineOtherRead_scalar]
    have h := DFunLike.congr_fun (closedOrdinaryLaurentToLine_pos K) (C a)
    change closedOrdinaryLaurentToLine K (closedVReferenceRead K (C a)) =
      lineCommonRead K (closedOrdinaryPolynomialToLine K (C a)) at h
    rwa [closedOrdinaryPolynomialToLine_C] at h
  · change closedOrdinaryLaurentToLine K (closedVReferenceNegative K X) =
      lineOtherRead K (closedOrdinaryPolynomialToLine K X)
    rw [closedVReferenceNegative_X, closedOrdinaryLaurentToLine_inv, closedOrdinaryPolynomialToLine_X,
      lineOtherRead_x]

#print axioms closedOrdinaryLaurentToLine_pos
#print axioms closedOrdinaryLaurentToLine_neg
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
