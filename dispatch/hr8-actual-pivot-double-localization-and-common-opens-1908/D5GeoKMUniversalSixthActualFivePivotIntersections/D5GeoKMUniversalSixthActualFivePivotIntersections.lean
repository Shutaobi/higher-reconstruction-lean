import D5GeoKMUniversalSixthActualReciprocalEquiv
import D5GeoKMUniversalResidualDenseEquiv

/-! The sixth actual universal V-open meets each of the five v-side
pivots in the literal approximation D(U P_v), with the original
Cartan reading. No global scheme identification follows from these
six affine descriptions alone. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance pivotSixthRing (r : Fin 5) : CommRing (EAt K r) :=
  Ideal.Quotient.commRing (pivotAtIdeal K r)
local instance pivotSixthModule (r : Fin 5) : Module (EAt K r) (EAt K r) :=
  @Semiring.toModule (EAt K r) (Ideal.Quotient.semiring (pivotAtIdeal K r))
local instance pivotSixthAction (r : Fin 5) : DistribMulAction (EAt K r) (EAt K r) :=
  (pivotSixthModule K r).toDistribMulAction
local instance oldVPivotSixthRing : CommRing (OldVChart K) :=
  Ideal.Quotient.commRing (oldVChartIdeal K)
local instance oldVPivotSixthModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance oldVPivotSixthAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (oldVPivotSixthModule K).toDistribMulAction

def sixthPivotNativeU (r : Fin 5) : EAt K r := eAtCoeff K r (MvPolynomial.X none)
def sixthPivotDenseU (r : Fin 5) : EAtDense K r := residualOpen K r (sixthPivotNativeU K r)

abbrev SixthPivotDoubleOpen (r : Fin 5) := Localization.Away (sixthPivotDenseU K r)

def sixthPivotDoubleRead (r : Fin 5) : EAt K r →+* SixthPivotDoubleOpen K r := algebraMap _ _
def sixthPivotFromDenseRead (r : Fin 5) : EAtDense K r →+* SixthPivotDoubleOpen K r := algebraMap _ _

def sixthPivotDenominator (r : Fin 5) : EAt K r :=
  eAtCoeff K r (vProduct K) * sixthPivotNativeU K r

omit [CharZero K] in
theorem sixthPivotDouble_isLocalization (r : Fin 5) :
    IsLocalization.Away (sixthPivotDenominator K r) (SixthPivotDoubleOpen K r) := by
  letI : IsLocalization.Away ((algebraMap (EAt K r) (EAtDense K r)) (sixthPivotNativeU K r))
      (SixthPivotDoubleOpen K r) := by
    change IsLocalization.Away (sixthPivotDenseU K r) (Localization.Away (sixthPivotDenseU K r))
    infer_instance
  exact IsLocalization.Away.mul' (EAtDense K r) (SixthPivotDoubleOpen K r) (eAtCoeff K r (vProduct K))
    (sixthPivotNativeU K r)

private theorem universal_sixth_pivot_dense_coeff (r : Fin 5) (a : Cartan K) :
    residual_dense_equiv K r (residualOpen K r (eAtCoeff K r a)) = gCoeff K a := by
  change residualDenseToOld K r (residualOpen K r (eAtCoeff K r a)) = _
  rw [residualDenseToOld_read, residualDenseSigma_C]

private theorem sixthPivot_localizer_transport (r : Fin 5) :
    (Submonoid.powers (sixthPivotDenseU K r)).map (residual_dense_equiv K r).toMonoidHom =
      Submonoid.powers (gCoeff K (MvPolynomial.X none)) := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (universal_sixth_pivot_dense_coeff K r (MvPolynomial.X none))

def sixthPivotToOldCommonEquiv (r : Fin 5) : SixthPivotDoubleOpen K r ≃+* OldVDenseU K :=
  IsLocalization.ringEquivOfRingEquiv (SixthPivotDoubleOpen K r) (OldVDenseU K)
    (residual_dense_equiv K r) (sixthPivot_localizer_transport K r)

theorem sixthPivotToOldCommonEquiv_read (r : Fin 5) (x : EAtDense K r) :
    sixthPivotToOldCommonEquiv K r (sixthPivotFromDenseRead K r x) =
      exactOldVDenseURead K (residual_dense_equiv K r x) :=
  IsLocalization.ringEquivOfRingEquiv_eq (S := SixthPivotDoubleOpen K r) (Q := OldVDenseU K)
    (sixthPivot_localizer_transport K r) x

def sixthPivotToSixthCommonEquiv (r : Fin 5) : SixthPivotDoubleOpen K r ≃+* OldUPrincipalV K :=
  (sixthPivotToOldCommonEquiv K r).trans (exactReciprocalSixthCommonEquiv K).symm

theorem sixthPivotToSixthCommonEquiv_marked (r : Fin 5) (a : Cartan K) :
    sixthPivotToSixthCommonEquiv K r (sixthPivotDoubleRead K r (eAtCoeff K r a)) =
      universalOldVCartanToSixth K a := by
  change exactOldVDenseUToSixthV K (sixthPivotToOldCommonEquiv K r
    (sixthPivotFromDenseRead K r (residualOpen K r (eAtCoeff K r a)))) = _
  rw [sixthPivotToOldCommonEquiv_read, universal_sixth_pivot_dense_coeff]
  change exactOldVDenseUToSixthV K (exactOldVDenseUCartan K a) = _
  exact exactOldVDenseUToSixthV_Cartan K a

#print axioms sixthPivotDouble_isLocalization
#print axioms sixthPivotToOldCommonEquiv_read
#print axioms sixthPivotToSixthCommonEquiv
#print axioms sixthPivotToSixthCommonEquiv_marked

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
