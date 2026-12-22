import D5GeoKMOriginalNativeResidualPrincipal
import D5GeoKMOriginalFiniteSlotUnitUnion

/-! Unit test on the actual native localized product of marked
residual coordinates; no rewriting of a dependent localization type. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open scoped BigOperators
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization OriginalRatioAmbient
open HigherReconstruction.D5Contact.HROriginalPrincipalUnionPushout
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5)

theorem originalNativeResidualDenominator_prod (J : Finset (Fin 4)) :
    residualNative c i r (pivotSwitchDenominator K r J) =
      ∏ j ∈ J, residualNative c i r (projectiveValueAt K r j) := by
  simp only [pivotSwitchDenominator, switchDenominator, map_prod, ambientResidualRead_X]

theorem originalNativeResidualDenominator_union_units (J L : Finset (Fin 4))
    (T : Type u) [CommRing T] (f : NativePivotAt c i r →+* T)
    (hJ : IsUnit (f (residualNative c i r (pivotSwitchDenominator K r J))))
    (hL : IsUnit (f (residualNative c i r (pivotSwitchDenominator K r L)))) :
    IsUnit (f (residualNative c i r (pivotSwitchDenominator K r (J ∪ L)))) := by
  have hJ' : IsUnit (∏ j ∈ J, f (residualNative c i r (projectiveValueAt K r j))) := by
    simpa only [originalNativeResidualDenominator_prod, map_prod] using hJ
  have hL' : IsUnit (∏ j ∈ L, f (residualNative c i r (projectiveValueAt K r j))) := by
    simpa only [originalNativeResidualDenominator_prod, map_prod] using hL
  rw [originalNativeResidualDenominator_prod, map_prod]
  exact isUnit_prod_union_of_two _ J L hJ' hL'

#print axioms originalNativeResidualDenominator_prod
#print axioms originalNativeResidualDenominator_union_units
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
