import HROriginalKMClosedFirstRatioTorusChartRead
import HROriginalKMClosedVLaurentReciprocalLine

/-! The actual mixed overlap’s V-leg and the local normalization
torus use the same original polynomials. Their two marked coordinates
are inverse, exactly as in the native P¹. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
open HROriginalKMClosedVSpecialization HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (r : Fin 5)

local instance fifthTorusCompareChartRing : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

private theorem fifthFromV_unit :
    IsUnit (closedFirstRatioFromV K c i hi r (closedVActualTorusMark K c i hi r)) := by
  rw [closedFirstRatioFromV_mark]
  exact closedVReferenceInv_isUnit K

private def fifthFromVExtend : ClosedVWholeActualTorus K c i hi r →+* ClosedVReferenceTorus K :=
  IsLocalization.Away.lift (g := closedFirstRatioFromV K c i hi r) (closedVActualTorusMark K c i hi r)
    (fifthFromV_unit K c i hi r)

private theorem fifthFromVExtend_read (x : ClosedVField K c i hi r) :
    fifthFromVExtend K c i hi r (algebraMap (ClosedVField K c i hi r) (ClosedVWholeActualTorus K c i hi r) x) =
      closedFirstRatioFromV K c i hi r x :=
  IsLocalization.Away.lift_eq (g := closedFirstRatioFromV K c i hi r) (closedVActualTorusMark K c i hi r)
    (fifthFromV_unit K c i hi r) x

private theorem fifthFromVExtend_reciprocal :
    (fifthFromVExtend K c i hi r).comp (closedVWholeActualTorusEquiv K c i hi r).symm.toRingHom =
      closedVReferenceInvert K := by
  let e := closedVWholeActualTorusEquiv K c i hi r
  let a := algebraMap (ClosedVField K c i hi r) (ClosedVWholeActualTorus K c i hi r)
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial K))
  apply Polynomial.ringHom_ext
  · intro k
    let C := closedVActualPolynomialRead K c i hi r (MvPolynomial.C k)
    have hC : e (a C) = closedVReferenceRead K (Polynomial.C k) :=
      (closedVWholeActualTorusEquiv_read K c i hi r (MvPolynomial.C k)).trans (closedVToTorusPoly_C K r k)
    change fifthFromVExtend K c i hi r (e.symm (closedVReferenceRead K (Polynomial.C k))) =
      closedVReferenceInvert K (closedVReferenceRead K (Polynomial.C k))
    rw [← hC, e.symm_apply_apply]
    change fifthFromVExtend K c i hi r (a C) = closedVReferenceInvert K (e (a C))
    rw [hC, fifthFromVExtend_read,closedVReferenceInvert_scalar]
    exact closedFirstRatioFromV_C K c i hi r k
  · have hv : e (a (closedVActualTorusMark K c i hi r)) = closedVReferenceCoord K :=
      closedVWholeActualTorusEquiv_v K c i hi r
    change fifthFromVExtend K c i hi r (e.symm (closedVReferenceCoord K)) =
      closedVReferenceInvert K (closedVReferenceCoord K)
    rw [closedVReferenceInvert_coord, ← hv, e.symm_apply_apply, fifthFromVExtend_read, closedFirstRatioFromV_mark]

theorem closedFirstRatioFromV_poly (P : ClosedVPivotPoly K) :
    closedFirstRatioFromV K c i hi r (closedVActualPolynomialRead K c i hi r P) =
      closedVReferenceInvert K (closedVToTorusPoly K r P) := by
  let x := closedVActualPolynomialRead K c i hi r P
  let e := closedVWholeActualTorusEquiv K c i hi r
  let a := algebraMap (ClosedVField K c i hi r) (ClosedVWholeActualTorus K c i hi r)
  have h := DFunLike.congr_fun (fifthFromVExtend_reciprocal K c i hi r) (e (a x))
  change fifthFromVExtend K c i hi r (e.symm (e (a x))) = closedVReferenceInvert K (e (a x)) at h
  rw [e.symm_apply_apply, fifthFromVExtend_read] at h
  have hP : e (a x) = closedVToTorusPoly K r P := closedVWholeActualTorusEquiv_read K c i hi r P
  rwa [hP] at h

#print axioms closedFirstRatioFromV_poly
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
