import D5GeoKMNamedPrincipalLocalizationPushout
import D5GeoKMUniversalResidualNativeCategoricalPushout
import D5GeoKMOriginalResidualCanonicalPivotTransition

/-! Uniform literal principal localization of the native completed
residual pivot, with the original switched denominator still marked.
The universal pivot and the native quotient are not interchanged. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5)

open OriginalRatioAmbient NamedPrincipalBaseChange
variable (J : Finset (Fin 4))

local instance originalNativeResidualPrincipalAction : DistribMulAction (NativePivotAt c i r) (NativePivotAt c i r) :=
  (@Semiring.toModule (NativePivotAt c i r)
    (Ideal.Quotient.semiring (nativePivotAtIdeal c i r))).toDistribMulAction

abbrev OriginalNativeResidualPrincipal :=
  Localization.Away (residualNative c i r (pivotSwitchDenominator K r J))

def originalNativeResidualPrincipalRead :
    NativePivotAt c i r →+* OriginalNativeResidualPrincipal c i r J :=
  algebraMap _ _

def originalNativeResidualPrincipalOld :
    SwitchedPivot K r J →+* OriginalNativeResidualPrincipal c i r J :=
  localizeAlong (residualNative c i r) (pivotSwitchDenominator K r J)

theorem originalNativeResidualPrincipalOld_read (x : EAt K r) :
    originalNativeResidualPrincipalOld c i r J (openSwitchedPivot K r J x) =
      originalNativeResidualPrincipalRead c i r J (residualNative c i r x) :=
  localizeAlong_read (residualNative c i r) (pivotSwitchDenominator K r J) x

theorem originalNativeResidualPrincipal_isPushout :
    IsPushout (CommRingCat.ofHom (openSwitchedPivot K r J))
      (CommRingCat.ofHom (residualNative c i r))
      (CommRingCat.ofHom (originalNativeResidualPrincipalOld c i r J))
      (CommRingCat.ofHom (originalNativeResidualPrincipalRead c i r J)) :=
  principalLocalization_isPushout (residualNative c i r) (pivotSwitchDenominator K r J)

#print axioms originalNativeResidualPrincipalOld_read
#print axioms originalNativeResidualPrincipal_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
