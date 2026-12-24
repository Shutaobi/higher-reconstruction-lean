import HROriginalKMOriginalArcSixthPolynomial
import D5GeoKMUniversalSixthActualElimination

/-! The sixth original ratio chart keeps its actual H=1+V²Z as a
unit through both prescribed base changes. It reads this exact
polynomial on the genuine principal chart. This is the denominator
of the relative hypersurface residue after eliminating A. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
open GenericDoubleRoot Weyl Singular
open HROriginalSecondChartOriginalSurface HROriginalKMOriginalCartanBase HROriginalKMSixthPuHPolynomial
open HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
variable (K : Type u) [Field K] [CharZero K] (c : K)

local instance actualSixthArcRingResidue81 :
    CommRing (firstArcTensor c (originalSixthSurfaceScalar K)) :=
  firstArcTensor_commRing c (originalSixthSurfaceScalar K)
local instance actualSixthOldLocRingResidue81 : CommRing (OldSixthPuHPolynomialRing K) :=
  inferInstanceAs (CommRing (Localization.Away (oldSixthPuHDenominator K)))
local instance actualSixthArcLocRingResidue81 : CommRing (OriginalSixthArcPolynomialOpen K c) :=
  inferInstanceAs (CommRing (Localization.Away (originalSixthArcPuH K c)))
local instance actualSixthOldCartanResidue81 : Algebra (OriginalSixthBase K) (OldUBase K) :=
  (oldUSixthBScalar K).toAlgebra

def actualOriginalSixthRelativeH81 : firstArcTensor c (originalSixthSurfaceScalar K) :=
  chartToFirstArcTensor c (originalSixthSurfaceScalar K) (oldUBaseToPu K (oldUH K))

omit [CharZero K] in
theorem actualSixthOldRead_V81 :
    oldUBase_polynomial_over_originalB K (oldUV K) = MvPolynomial.X false := by
  change MvPolynomial.sumToIter K Bool (Fin 5)
    (MvPolynomial.rename _ (MvPolynomial.X OldUParam.v)) = _
  rw [MvPolynomial.rename_X]
  change MvPolynomial.sumToIter K Bool (Fin 5) (MvPolynomial.X (Sum.inl false)) = _
  exact MvPolynomial.sumToIter_Xl K Bool (Fin 5) false

omit [CharZero K] in
theorem actualSixthOldRead_Z81 :
    oldUBase_polynomial_over_originalB K (oldUZ K) = MvPolynomial.X true := by
  change MvPolynomial.sumToIter K Bool (Fin 5)
    (MvPolynomial.rename _ (MvPolynomial.X OldUParam.z)) = _
  rw [MvPolynomial.rename_X]
  change MvPolynomial.sumToIter K Bool (Fin 5) (MvPolynomial.X (Sum.inl true)) = _
  exact MvPolynomial.sumToIter_Xl K Bool (Fin 5) true

theorem originalActualSixthRelativeHPolynomialRead81 :
    originalArcSixthPolynomialEquiv K c (actualOriginalSixthRelativeH81 K c) =
      algebraMap (OriginalSixthArcPolynomial K) (OriginalSixthArcPolynomialOpen K c)
        (1 + MvPolynomial.X false ^ 2 * MvPolynomial.X true) := by
  unfold actualOriginalSixthRelativeH81
  rw [originalArcSixthPolynomialEquiv_old]
  change originalSixthArcOldRead K c
    (oldSixthPuHLocalizationEquiv K (oldUPuEliminationEquiv K (oldUBaseToPu K (oldUH K)))) = _
  rw [oldUPuElimination_read, oldSixthPuHLocalizationEquiv_read]
  unfold originalSixthArcOldRead
  refine (localizeAlong_read (originalSixthArcSpecialize K c) (oldSixthPuHDenominator K)
    (oldUBase_polynomial_over_originalB K (oldUH K))).trans ?_
  have hp : originalSixthArcSpecialize K c (oldUBase_polynomial_over_originalB K (oldUH K)) =
      (1 + MvPolynomial.X false ^ 2 * MvPolynomial.X true : OriginalSixthArcPolynomial K) := by
    rw [oldUH, map_add,map_mul,map_pow,map_one,actualSixthOldRead_V81,actualSixthOldRead_Z81]
    unfold originalSixthArcSpecialize
    simp only [map_add,map_mul,map_pow,map_one,MvPolynomial.map_X]
  exact congrArg (algebraMap (OriginalSixthArcPolynomial K) (OriginalSixthArcPolynomialOpen K c)) hp

private theorem actualResidueUnitMap81 (R S : Type u) [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (h : IsUnit x) : IsUnit (f x) := h.map f

private theorem actualResidueUnitEquiv81 (R S : Type u) [CommRing R] [CommRing S]
    (f : R ≃+* S) (x : R) (h : IsUnit x) : IsUnit (f x) := h.map f.toRingHom

theorem originalActualSixthRelativeHUnitFirstArc81 :
    IsUnit (actualOriginalSixthRelativeH81 K c) :=
  @actualResidueUnitMap81 (OldUPrincipal K) (firstArcTensor c (originalSixthSurfaceScalar K))
    (inferInstanceAs (CommRing (OldUPrincipal K))) (firstArcTensor_commRing c (originalSixthSurfaceScalar K))
    (chartToFirstArcTensor c (originalSixthSurfaceScalar K)) (oldUBaseToPu K (oldUH K))
    (actual_oldU_H_unit_on_universal_Pu K)

theorem originalActualSixthRelativeHUnitPolynomial81 :
    IsUnit (algebraMap (OriginalSixthArcPolynomial K) (OriginalSixthArcPolynomialOpen K c)
        (1 + MvPolynomial.X false ^ 2 * MvPolynomial.X true)) := by
  rw [← originalActualSixthRelativeHPolynomialRead81]
  exact @actualResidueUnitEquiv81 (firstArcTensor c (originalSixthSurfaceScalar K))
    (OriginalSixthArcPolynomialOpen K c) (firstArcTensor_commRing c (originalSixthSurfaceScalar K))
    (actualSixthArcLocRingResidue81 K c) (originalArcSixthPolynomialEquiv K c)
    (actualOriginalSixthRelativeH81 K c) (originalActualSixthRelativeHUnitFirstArc81 K c)

variable (i : K) (hi : i ^ 2 = -1)
local instance actualSixthArcSecondRingResidue81 :
    CommRing (secondCompletedArcTensor c (originalSixthSurfaceScalar K) i hi) :=
  secondCompletedArcTensor_commRing c (originalSixthSurfaceScalar K) i hi

theorem originalActualSixthRelativeHUnitCompleted81 :
    IsUnit (firstArcToSecondArcTensor c (originalSixthSurfaceScalar K) i hi
      (actualOriginalSixthRelativeH81 K c)) :=
  @actualResidueUnitMap81 (firstArcTensor c (originalSixthSurfaceScalar K))
    (secondCompletedArcTensor c (originalSixthSurfaceScalar K) i hi)
    (firstArcTensor_commRing c (originalSixthSurfaceScalar K))
    (secondCompletedArcTensor_commRing c (originalSixthSurfaceScalar K) i hi)
    (firstArcToSecondArcTensor c (originalSixthSurfaceScalar K) i hi)
    (actualOriginalSixthRelativeH81 K c) (originalActualSixthRelativeHUnitFirstArc81 K c)

#print axioms actualSixthOldRead_V81
#print axioms actualSixthOldRead_Z81
#print axioms originalActualSixthRelativeHPolynomialRead81
#print axioms originalActualSixthRelativeHUnitFirstArc81
#print axioms originalActualSixthRelativeHUnitPolynomial81
#print axioms originalActualSixthRelativeHUnitCompleted81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
end
