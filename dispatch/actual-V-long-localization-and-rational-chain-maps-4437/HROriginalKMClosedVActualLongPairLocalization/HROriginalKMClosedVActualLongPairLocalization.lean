import HROriginalKMClosedVActualPolynomialRead
import HROriginalKMClosedVActualTorusMark
import HROriginalKMClosedVPairDenominators

/-! Each strictly non-adjacent V/V pair in the actual closed
scheme fibre is the literal D(v) on its first whole chart. This
is a localization equivalence on exactly the original pair ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands
open HROriginalChartFieldFibre HROriginalKMOriginalFieldFibrePairs HROriginalSecondChartOriginalSurface
open HROriginalKMSixChartActualPrincipalRings HROriginalKMClosedAdjacentVPair
universe u
variable (K : Type u) [Field K]

theorem closedVSwitchDen_unit_of_v {B : Type u} [CommRing B] (f : ClosedVPivotPoly K →+* B)
    (r : Fin 5) (J : Finset (Fin 4)) (hv : IsUnit (f (closedVv K))) :
    IsUnit (f (closedVPivotSpecialize K r (pivotSwitchDenominator K r J))) := by
  classical
  have hp : IsUnit (f (closedVp K)) := isUnit_of_dvd_unit (map_dvd f (show closedVp K ∣ closedVv K from dvd_mul_right _ _)) hv
  have hq : IsUnit (f (closedVq K)) := isUnit_of_dvd_unit (map_dvd f (show closedVq K ∣ closedVv K from dvd_mul_left _ _)) hv
  rw [closedVSwitchDen_specialize, map_prod]
  induction J using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnit_one
  | @insert j J hj ih =>
    rw [Finset.prod_insert hj, closedVPivotSpecialize_projective]
    refine IsUnit.mul ?_ ih
    by_cases h : j.castSucc < r
    · rw [if_pos h, map_mul, map_pow]
      exact hp.mul (hv.pow _)
    · rw [if_neg h, map_mul, map_pow]
      exact hq.mul (hv.pow _)

private def sameBaseAwayEquiv {A : Type u} [CommRing A] (d v : A)
    (hd : IsUnit (algebraMap A (Localization.Away v) d))
    (hv : IsUnit (algebraMap A (Localization.Away d) v)) :
    Localization.Away d ≃+* Localization.Away v :=
  RingEquiv.ofRingHom (IsLocalization.Away.lift d hd) (IsLocalization.Away.lift v hv)
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers v)
      apply RingHom.ext
      intro x
      change IsLocalization.Away.lift d hd (IsLocalization.Away.lift v hv (algebraMap A (Localization.Away v) x)) = _
      rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
      rfl)
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers d)
      apply RingHom.ext
      intro x
      change IsLocalization.Away.lift v hv (IsLocalization.Away.lift d hd (algebraMap A (Localization.Away d) x)) = _
      rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
      rfl)

private theorem sameBaseAwayEquiv_read {A : Type u} [CommRing A] (d v : A)
    (hd : IsUnit (algebraMap A (Localization.Away v) d))
    (hv : IsUnit (algebraMap A (Localization.Away d) v)) (x : A) :
    sameBaseAwayEquiv d v hd hv (algebraMap A (Localization.Away d) x) =
      algebraMap A (Localization.Away v) x :=
  IsLocalization.Away.lift_eq d hd x

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1) (r s : Fin 5)
local instance closedVActualLongField : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)
abbrev closedVActualLongDen := originalSixFieldPairFstDen K c i hi (residue c) (some r) (some s)

theorem closedVActualLongDen_read :
    closedVActualLongDen K c i hi r s = closedVActualPolynomialRead K c i hi r
      (closedVPivotSpecialize K r (pivotSwitchDenominator K r (slotBand r s))) := by
  let e := closedVActualFibreEquiv K c i hi r
  have hu : e (closedVActualLongDen K c i hi r s) = closedVHypersurfaceRead K r
      (closedVPivotSpecialize K r (pivotSwitchDenominator K r (slotBand r s))) :=
    closedVActualFibreEquiv_read K c i hi r _
  exact e.injective (hu.trans (closedVActualPolynomialRead_equiv K c i hi r _).symm)

theorem closedVActualLong_v_read :
    closedVActualTorusMark K c i hi r = closedVActualPolynomialRead K c i hi r (closedVv K) :=
  (closedVActualFibreEquiv K c i hi r).injective ((originalClosedVFibre_v_read K c i hi r).trans
    (closedVActualPolynomialRead_equiv K c i hi r _).symm)

private theorem closedVActualLong_at_v :
    IsUnit (algebraMap (ClosedVField K c i hi r) (Localization.Away (closedVActualTorusMark K c i hi r))
      (closedVActualLongDen K c i hi r s)) := by
  let v : ClosedVField K c i hi r := closedVActualTorusMark K c i hi r
  let w := closedVActualPolynomialRead K c i hi r
  let f := algebraMap (ClosedVField K c i hi r) (Localization.Away v)
  have hv : IsUnit (f (w (closedVv K))) := by
    rw [← closedVActualLong_v_read K c i hi r]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away v) v
  rw [closedVActualLongDen_read]
  exact closedVSwitchDen_unit_of_v K (f.comp w) r (slotBand r s) hv

private theorem closedVActual_v_at_long (h : r.val+1 < s.val) :
    IsUnit (algebraMap (ClosedVField K c i hi r) (Localization.Away (closedVActualLongDen K c i hi r s))
      (closedVActualTorusMark K c i hi r)) := by
  let d := closedVActualLongDen K c i hi r s
  let f := algebraMap (ClosedVField K c i hi r) (Localization.Away d)
  have h0 := map_dvd (closedVActualPolynomialRead K c i hi r) (closedVSwitchDen_farLeft K r s h)
  have hw : closedVActualTorusMark K c i hi r ∣ d := by
    rw [closedVActualLong_v_read K c i hi r, show d = _ from closedVActualLongDen_read K c i hi r s]
    exact h0
  exact isUnit_of_dvd_unit (map_dvd f hw) (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d)

def closedVActualLongPairLocalization (h : r.val+1 < s.val) :
    originalSixFieldPair K c i hi (residue c) (some r) (some s) ≃+*
      Localization.Away (closedVActualTorusMark K c i hi r) :=
  (originalSixFieldPairFstEquiv K c i hi (residue c) (some r) (some s)).symm.trans
    (sameBaseAwayEquiv (closedVActualLongDen K c i hi r s) (closedVActualTorusMark K c i hi r)
      (closedVActualLong_at_v K c i hi r s) (closedVActual_v_at_long K c i hi r s h))

theorem closedVActualLongPairLocalization_fst (h : r.val+1 < s.val) (a : ClosedVField K c i hi r) :
    closedVActualLongPairLocalization K c i hi r s h
      (originalSixFieldPairFst K c i hi (residue c) (some r) (some s) a) = algebraMap _ _ a := by
  rw [← originalSixFieldPairFstEquiv_read K c i hi (residue c) (some r) (some s)]
  change sameBaseAwayEquiv (closedVActualLongDen K c i hi r s) (closedVActualTorusMark K c i hi r)
    (closedVActualLong_at_v K c i hi r s) (closedVActual_v_at_long K c i hi r s h)
    ((originalSixFieldPairFstEquiv K c i hi (residue c) (some r) (some s)).symm
      (originalSixFieldPairFstEquiv K c i hi (residue c) (some r) (some s) (algebraMap _ _ a))) = _
  rw [RingEquiv.symm_apply_apply]
  exact sameBaseAwayEquiv_read (closedVActualLongDen K c i hi r s) (closedVActualTorusMark K c i hi r)
    (closedVActualLong_at_v K c i hi r s) (closedVActual_v_at_long K c i hi r s h) a

#print axioms closedVSwitchDen_unit_of_v
#print axioms closedVActualLongPairLocalization
#print axioms closedVActualLongPairLocalization_fst
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
