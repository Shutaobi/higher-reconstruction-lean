import D5ActualIndependentOldZeroCartanCover
import D5ActualIndependentOldOriginPullbackCompare
import HROriginalKMNativeFreePolynomialBaseChange
import HROriginalKMSecondChartOriginalSurfaceRing

/-! On all five actual residual opens the ordinary K-M Cartan-origin
fibre is affine two-space over K. Both the original pivot and the
origin-field projections are retained under the same comparison. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual HROriginalKMSixChartSurfaceRingDiagram HROriginalKMOriginalCartanBase
open HROriginalKMIndependentOldRawAtlas
open HROriginalSecondChartOriginalSurface HROriginalKMNativeSpecPushout
open HROriginalKMPrincipalRingScheme HROriginalKMMarkedAffineProduct
universe u
variable (K : Type u) [Field K]

local instance oldOriginPivotAlgebra (r : Fin 5) : Algebra (OriginalResidualBase K) (EAt K r) :=
  (originalResidualBScalar K r).toAlgebra

abbrev OriginalOldOriginPlane := MvPolynomial Bool K

def oldOriginPivotAffineRead (r : Fin 5) : EAt K r →+* OriginalOldOriginPlane K :=
  (MvPolynomial.map (originalCartanOrigin K)).comp (originalResidualPolynomialEquiv K r).toRingEquiv.toRingHom

private theorem pivotOriginalCartan_preserved (r : Fin 5) :
    (originalResidualPolynomialEquiv K r).toRingEquiv.toRingHom.comp
      ((originalPivotSurfaceScalar K r).comp (originalBToSurface K)) =
        (MvPolynomial.C : OriginalParameters K →+* OriginalResidualPolynomial K) := by
  rw [originalPivotSurfaceScalar_Cartan]
  exact RingHom.ext (fun b => (originalResidualPolynomialEquiv K r).commutes b)

theorem oldOriginPivotAffine_isPushout (r : Fin 5) :
    IsPushout (CommRingCat.ofHom (originalCartanOrigin K))
      (CommRingCat.ofHom ((originalPivotSurfaceScalar K r).comp (originalBToSurface K)))
      (CommRingCat.ofHom (MvPolynomial.C : K →+* OriginalOldOriginPlane K))
      (CommRingCat.ofHom (oldOriginPivotAffineRead K r)) :=
  (originalOrigin_reindex_pushout_left (originalResidualPolynomialEquiv K r).toRingEquiv
    ((originalPivotSurfaceScalar K r).comp (originalBToSurface K)) MvPolynomial.C
    (originalCartanOrigin K) (MvPolynomial.map (originalCartanOrigin K)) MvPolynomial.C
    (freePolynomial_baseChange_isPushout Bool (originalCartanOrigin K))
    (pivotOriginalCartan_preserved K r)).flip

variable [CharZero K]

def oldOriginPivotPlaneToOld (r : Fin 5) :
    Spec (CommRingCat.of (OriginalOldOriginPlane K)) ⟶ Spec (originalSixChartRing K (some r)) :=
  exactSpecMap (oldOriginPivotAffineRead K r)

def oldOriginPivotPlaneToField :
    Spec (CommRingCat.of (OriginalOldOriginPlane K)) ⟶ Spec (CommRingCat.of K) :=
  exactSpecMap (MvPolynomial.C : K →+* OriginalOldOriginPlane K)

theorem oldOriginPivotPlane_isPullback (r : Fin 5) :
    IsPullback (oldOriginPivotPlaneToOld K r) (oldOriginPivotPlaneToField K)
      (independentOldWireSixIncl K (some r) ≫ independentOldRawWireProjection K ≫
        exactSpecMap (originalBToSurface K)) (exactSpecMap (originalCartanOrigin K)) := by
  rw [← Category.assoc, independentOldWireSixIncl_reads]
  have h := nativeSpec_of_ring_pushout (oldOriginPivotAffine_isPushout K r)
  simpa only [oldOriginPivotPlaneToOld, oldOriginPivotPlaneToField, exactSpecMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, originalSixChartScalar] using h

def independentOldZeroPivotPlaneIso (r : Fin 5) :
    independentOldZeroCartanChart K (some r) ≅ Spec (CommRingCat.of (OriginalOldOriginPlane K)) :=
  originalOrigin_samePullbackIso (independentOldZeroCartanChart_overCartan K (some r))
    (oldOriginPivotPlane_isPullback K r)

theorem independentOldZeroPivotPlaneIso_reads_old (r : Fin 5) :
    (independentOldZeroPivotPlaneIso K r).hom ≫ oldOriginPivotPlaneToOld K r =
      independentOldZeroCartanChartToOld K (some r) :=
  originalOrigin_samePullbackIso_fst _ _

theorem independentOldZeroPivotPlaneIso_reads_originField (r : Fin 5) :
    (independentOldZeroPivotPlaneIso K r).hom ≫ oldOriginPivotPlaneToField K =
      independentOldZeroCartanChartToBase K (some r) ≫ exactSpecMap (originalWireZeroCartanConstant K) :=
  originalOrigin_samePullbackIso_snd _ _

#print axioms oldOriginPivotAffine_isPushout
#print axioms oldOriginPivotPlane_isPullback
#print axioms independentOldZeroPivotPlaneIso_reads_old
#print axioms independentOldZeroPivotPlaneIso_reads_originField
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
