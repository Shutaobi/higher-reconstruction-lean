import HROriginalKMClosedVTorusEquiv
import HROriginalKMClosedVActualPolynomialRead
import HROriginalKMClosedVActualTorusMark

/-! The literal D(v) on any of the five original closed whole
chart rings. The previously computed Laurent equivalence is now
an equivalence on the same original chart, with the given v. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedVPolynomial
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (r : Fin 5)

local instance closedVActualTorusFieldRing : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

abbrev ClosedVWholeActualTorus := Localization.Away (closedVActualTorusMark K c i hi r)

private def closedVActualTorusBaseEquiv : ClosedVField K c i hi r ≃+* ClosedVDoubleQuot K r :=
  (closedVActualFibreEquiv K c i hi r).trans (Ideal.quotEquivOfEq
    (closedVDoubleEquationIdeal_eq_principal r (closedVp K) (closedVq K)).symm)

private theorem closedVActualTorusBaseEquiv_mk (P : ClosedVPivotPoly K) :
    closedVActualTorusBaseEquiv K c i hi r (closedVActualPolynomialRead K c i hi r P) = closedVDoubleMk K r P := by
  change (Ideal.quotEquivOfEq (closedVDoubleEquationIdeal_eq_principal r (closedVp K) (closedVq K)).symm)
    (closedVActualFibreEquiv K c i hi r (closedVActualPolynomialRead K c i hi r P)) = _
  rw [closedVActualPolynomialRead_equiv]
  rfl

private theorem closedVActualTorusBaseEquiv_v :
    closedVActualTorusBaseEquiv K c i hi r (closedVActualTorusMark K c i hi r) = closedVDoubleMk K r (closedVv K) := by
  change (Ideal.quotEquivOfEq (closedVDoubleEquationIdeal_eq_principal r (closedVp K) (closedVq K)).symm)
    (closedVActualFibreEquiv K c i hi r (closedVActualTorusMark K c i hi r)) = _
  rw [closedVActualTorusMark_reads, originalClosedVFibre_v_read]
  rfl

private theorem closedVActualTorusBasePowers :
    (Submonoid.powers (closedVActualTorusMark K c i hi r)).map
        (closedVActualTorusBaseEquiv K c i hi r).toMonoidHom =
      Submonoid.powers (closedVDoubleMk K r (closedVv K)) :=
  (Submonoid.map_powers _ _).trans (congrArg Submonoid.powers (closedVActualTorusBaseEquiv_v K c i hi r))

private def closedVActualTorusBaseLocEquiv : ClosedVWholeActualTorus K c i hi r ≃+* ClosedVActualTorus K r :=
  IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (closedVActualTorusMark K c i hi r))
    (T := Submonoid.powers (closedVDoubleMk K r (closedVv K)))
    (ClosedVWholeActualTorus K c i hi r) (ClosedVActualTorus K r)
    (closedVActualTorusBaseEquiv K c i hi r) (closedVActualTorusBasePowers K c i hi r)

private theorem closedVActualTorusBaseLocEquiv_read (z : ClosedVField K c i hi r) :
    closedVActualTorusBaseLocEquiv K c i hi r (algebraMap _ _ z) =
      algebraMap (ClosedVDoubleQuot K r) (ClosedVActualTorus K r) (closedVActualTorusBaseEquiv K c i hi r z) :=
  IsLocalization.ringEquivOfRingEquiv_eq
    (M := Submonoid.powers (closedVActualTorusMark K c i hi r))
    (T := Submonoid.powers (closedVDoubleMk K r (closedVv K)))
    (S := ClosedVWholeActualTorus K c i hi r) (Q := ClosedVActualTorus K r)
    (j := closedVActualTorusBaseEquiv K c i hi r) (closedVActualTorusBasePowers K c i hi r) z

def closedVWholeActualTorusEquiv : ClosedVWholeActualTorus K c i hi r ≃+* ClosedVReferenceTorus K :=
  (closedVActualTorusBaseLocEquiv K c i hi r).trans (closedVActualTorusEquiv K r)

theorem closedVWholeActualTorusEquiv_read (P : ClosedVPivotPoly K) :
    closedVWholeActualTorusEquiv K c i hi r (algebraMap _ _ (closedVActualPolynomialRead K c i hi r P)) =
      closedVToTorusPoly K r P := by
  change closedVActualTorusEquiv K r
    (closedVActualTorusBaseLocEquiv K c i hi r (algebraMap _ _ (closedVActualPolynomialRead K c i hi r P))) = _
  rw [closedVActualTorusBaseLocEquiv_read, closedVActualTorusBaseEquiv_mk]
  exact closedVActualTorusEquiv_read K r P

theorem closedVWholeActualTorusEquiv_v :
    closedVWholeActualTorusEquiv K c i hi r (algebraMap _ _ (closedVActualTorusMark K c i hi r)) =
      closedVReferenceCoord K := by
  change closedVActualTorusEquiv K r
    (closedVActualTorusBaseLocEquiv K c i hi r (algebraMap _ _ (closedVActualTorusMark K c i hi r))) = _
  rw [closedVActualTorusBaseLocEquiv_read, closedVActualTorusBaseEquiv_v]
  change closedVActualTorusEquiv K r (closedVActualTorusRead K r (closedVv K)) = _
  rw [closedVActualTorusEquiv_read, closedVv, map_mul, closedVToTorusPoly_p, closedVToTorusPoly_q,
    closedVReference_pq]

#print axioms closedVWholeActualTorusEquiv
#print axioms closedVWholeActualTorusEquiv_read
#print axioms closedVWholeActualTorusEquiv_v
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
