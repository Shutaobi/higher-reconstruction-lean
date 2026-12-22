import D5GeoKMOriginalNativeResidualRefine
import D5GeoKMOriginalNativeVVOverWire

/-! The genuine triple of residual pivots is localized at the actual
union of its two switching bands. The old triple and the completed
contraction target have their own explicit arrows into that ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotUnion OriginalRatioAmbient.HROriginalSecondPivotBands
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5)

open HROriginalSecondChartOriginalSurface
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
variable [CharZero K]
variable (s t : Fin 5)

def originalVVVSurface (K : Type u) [Field K] [CharZero K] (r s t : Fin 5) :
    HROriginalWireBase.Surface K →+* SwitchedPivot K r (tripleBand r s t) :=
  (openSwitchedPivot K r (tripleBand r s t)).comp (originalPivotSurfaceScalar K r)

abbrev OriginalNativeVVV := OriginalNativeResidualPrincipal c i r (tripleBand r s t)

def originalNativeVVVOld :
    SwitchedPivot K r (tripleBand r s t) →+* OriginalNativeVVV c i r s t :=
  originalNativeResidualPrincipalOld c i r (tripleBand r s t)

def originalNativeVVVBase : Local.BaseRing c →+* OriginalNativeVVV c i r s t :=
  (originalNativeResidualPrincipalRead c i r (tripleBand r s t)).comp (originalFiveCompletedBase c i r)

theorem originalNativeVVV_isPushout :
    IsPushout (CommRingCat.ofHom (originalVVVSurface K r s t))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (originalNativeVVVOld c i r s t))
      (CommRingCat.ofHom (originalNativeVVVBase c i r s t)) :=
  (originalFiveCompleted_isPushout_overWire c i r).paste_horiz
    (originalNativeResidualPrincipal_isPushout c i r (tripleBand r s t))

def originalNativeVVVLeft :
    CommRingCat.of (OriginalNativeVV c i r s) ⟶ CommRingCat.of (OriginalNativeVVV c i r s t) :=
  originalNativeResidualRefine c i r (slotBand r s) (tripleBand r s t) Finset.subset_union_left

def originalNativeVVVRight :
    CommRingCat.of (OriginalNativeVV c i r t) ⟶ CommRingCat.of (OriginalNativeVVV c i r s t) :=
  originalNativeResidualRefine c i r (slotBand r t) (tripleBand r s t) Finset.subset_union_right

omit [CharZero K] in
theorem originalNativeVVVLeft_chart :
    CommRingCat.ofHom (originalNativeVVFirst c i r s) ≫ originalNativeVVVLeft c i r s t =
      CommRingCat.ofHom (originalNativeResidualPrincipalRead c i r (tripleBand r s t)) :=
  originalNativeResidualRefine_chart c i r (slotBand r s) (tripleBand r s t) Finset.subset_union_left

omit [CharZero K] in
theorem originalNativeVVVRight_chart :
    CommRingCat.ofHom (originalNativeVVFirst c i r t) ≫ originalNativeVVVRight c i r s t =
      CommRingCat.ofHom (originalNativeResidualPrincipalRead c i r (tripleBand r s t)) :=
  originalNativeResidualRefine_chart c i r (slotBand r t) (tripleBand r s t) Finset.subset_union_right

#print axioms originalNativeVVV_isPushout
#print axioms originalNativeVVVLeft_chart
#print axioms originalNativeVVVRight_chart
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
