import D5ActualWholeCentralOriginalCartan
import D5ActualIndependentOldOriginPullbackCompare
import HROriginalKMNativeFreePolynomialBaseChange
import HROriginalKMSecondChartOriginalSurfaceRing

/-! On all five actual residual opens the ordinary K-M Cartan-origin
fibre is affine two-space over K. Both the original pivot and the
origin-field projections are retained under the same comparison. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual HROriginalKMOriginalCartanBase
open HROriginalSecondChartOriginalSurface HROriginalKMNativeSpecPushout
open HROriginalKMMarkedAffineProduct
universe u
variable (K : Type u) [Field K]

local instance oldOriginPivotAlgebra (r : Fin 5) : Algebra (OriginalResidualBase K) (EAt K r) :=
  (originalResidualBScalar K r).toAlgebra

abbrev OriginalOldOriginPlane := MvPolynomial Bool K

def oldOriginPivotCartanRead (r : Fin 5) : OriginalParameters K →+* EAt K r :=
  (originalPivotSurfaceScalar K r).comp (originalBToSurface K)

def oldOriginPivotPolyRead : OriginalResidualPolynomial K →+* OriginalOldOriginPlane K :=
  MvPolynomial.map (originalCartanOrigin K)

def oldOriginPivotEquiv (r : Fin 5) : EAt K r ≃+* OriginalResidualPolynomial K :=
  (originalResidualPolynomialEquiv K r).toRingEquiv

def oldOriginPivotAffineRead (r : Fin 5) : EAt K r →+* OriginalOldOriginPlane K :=
  (oldOriginPivotPolyRead K).comp (oldOriginPivotEquiv K r).toRingHom

private theorem pivotOriginalCartan_preserved (r : Fin 5) :
    (oldOriginPivotEquiv K r).toRingHom.comp (oldOriginPivotCartanRead K r) =
        (MvPolynomial.C : OriginalParameters K →+* OriginalResidualPolynomial K) := by
  rw [oldOriginPivotCartanRead, originalPivotSurfaceScalar_Cartan]
  exact RingHom.ext (fun b => (originalResidualPolynomialEquiv K r).commutes b)

private theorem oldOriginPivotFreePoly_isPushout :
    IsPushout (CommRingCat.ofHom (MvPolynomial.C : OriginalParameters K →+* OriginalResidualPolynomial K))
      (CommRingCat.ofHom (originalCartanOrigin K)) (CommRingCat.ofHom (oldOriginPivotPolyRead K))
      (CommRingCat.ofHom (MvPolynomial.C : K →+* OriginalOldOriginPlane K)) :=
  freePolynomial_baseChange_isPushout Bool (originalCartanOrigin K)

private theorem oldOriginPivotAffine_isPushout_preflip (r : Fin 5) :
    IsPushout (CommRingCat.ofHom (oldOriginPivotCartanRead K r))
      (CommRingCat.ofHom (originalCartanOrigin K)) (CommRingCat.ofHom (oldOriginPivotAffineRead K r))
      (CommRingCat.ofHom (MvPolynomial.C : K →+* OriginalOldOriginPlane K)) :=
  originalOrigin_reindex_pushout_left
    (A := OriginalParameters K) (B := OriginalResidualPolynomial K) (C := K)
    (D := OriginalOldOriginPlane K) (E := EAt K r)
    (oldOriginPivotEquiv K r) (oldOriginPivotCartanRead K r)
    (MvPolynomial.C : OriginalParameters K →+* OriginalResidualPolynomial K) (originalCartanOrigin K)
    (oldOriginPivotPolyRead K) (MvPolynomial.C : K →+* OriginalOldOriginPlane K)
    (oldOriginPivotFreePoly_isPushout K) (pivotOriginalCartan_preserved K r)

theorem oldOriginPivotAffine_isPushout (r : Fin 5) :
    IsPushout (CommRingCat.ofHom (originalCartanOrigin K))
      (CommRingCat.ofHom (oldOriginPivotCartanRead K r))
      (CommRingCat.ofHom (MvPolynomial.C : K →+* OriginalOldOriginPlane K))
      (CommRingCat.ofHom (oldOriginPivotAffineRead K r)) :=
  (oldOriginPivotAffine_isPushout_preflip K r).flip

#print axioms pivotOriginalCartan_preserved
#print axioms oldOriginPivotFreePoly_isPushout
#print axioms oldOriginPivotAffine_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
