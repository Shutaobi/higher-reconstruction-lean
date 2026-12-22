import D5GeoKMOriginalNativeResidualPrincipal
import HROriginalKMSecondPivotUnion

/-! Actual completed further restriction in one fixed native residual
pivot. It consumes the independently defined old replaceSlotOpen and
the same native whole-chart structure map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotUnion OriginalRatioAmbient.HROriginalSecondPivotBands
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5)

variable (J L : Finset (Fin 4)) (h : J ⊆ L)

private theorem originalNativeResidualRefine_square :
    CommRingCat.ofHom (openSwitchedPivot K r J) ≫
        (CommRingCat.ofHom (replaceSlotOpen K r J L h) ≫ CommRingCat.ofHom (originalNativeResidualPrincipalOld c i r L)) =
      CommRingCat.ofHom (residualNative c i r) ≫ CommRingCat.ofHom (originalNativeResidualPrincipalRead c i r L) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change originalNativeResidualPrincipalOld c i r L (replaceSlotOpen K r J L h (openSwitchedPivot K r J a)) =
    originalNativeResidualPrincipalRead c i r L (residualNative c i r a)
  rw [replaceSlotOpen_read]
  exact originalNativeResidualPrincipalOld_read c i r L a

def originalNativeResidualRefine :
    CommRingCat.of (OriginalNativeResidualPrincipal c i r J) ⟶
      CommRingCat.of (OriginalNativeResidualPrincipal c i r L) :=
  (originalNativeResidualPrincipal_isPushout c i r J).desc
    (CommRingCat.ofHom (replaceSlotOpen K r J L h) ≫ CommRingCat.ofHom (originalNativeResidualPrincipalOld c i r L))
    (CommRingCat.ofHom (originalNativeResidualPrincipalRead c i r L)) (originalNativeResidualRefine_square c i r J L h)

theorem originalNativeResidualRefine_old :
    CommRingCat.ofHom (originalNativeResidualPrincipalOld c i r J) ≫ originalNativeResidualRefine c i r J L h =
      CommRingCat.ofHom (replaceSlotOpen K r J L h) ≫ CommRingCat.ofHom (originalNativeResidualPrincipalOld c i r L) :=
  (originalNativeResidualPrincipal_isPushout c i r J).inl_desc _ _ (originalNativeResidualRefine_square c i r J L h)

theorem originalNativeResidualRefine_chart :
    CommRingCat.ofHom (originalNativeResidualPrincipalRead c i r J) ≫ originalNativeResidualRefine c i r J L h =
      CommRingCat.ofHom (originalNativeResidualPrincipalRead c i r L) :=
  (originalNativeResidualPrincipal_isPushout c i r J).inr_desc _ _ (originalNativeResidualRefine_square c i r J L h)

#print axioms originalNativeResidualRefine_old
#print axioms originalNativeResidualRefine_chart
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
