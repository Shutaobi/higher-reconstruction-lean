import D5ActualKMSpinPlusWallUPlaneRead
import D5ActualIndependentOldOriginPullbackCompare
import HROriginalKMSecondChartOriginalSurfaceRing

/-! The actual original U sixth chart itself, with its Cartan arrow
from the same Wire projection, maps to the chosen polynomial wall open. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixthPuHPolynomial HROriginalKMOriginalCartanBase HROriginalSecondChartOriginalSurface
open HROriginalKMNativeSpecPushout
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusWallUActualCartan : OriginalParameters K →+* OldUPrincipal K :=
  (originalSixthSurfaceScalar K).comp (originalBToSurface K)

def actualKMSpinPlusWallUOriginalToAmbient : OldUPrincipal K →+* ActualKMSpinPlusWallUAmbientOpen K :=
  (actualKMSpinPlusWallOldPolyToAmbient K).comp (oldSixthPuHPolynomialEquiv K).toRingHom

private theorem actualKMSpinPlusWallUOriginalToAmbient_factor :
    actualKMSpinPlusWallUOriginalToAmbient K =
      (actualKMSpinPlusWallOldPolyToAmbient K).comp (oldSixthPuHPolynomialEquiv K).toRingHom := rfl

private theorem actualKMSpinPlusWallUOriginalAmbient_preflip :
    IsPushout (CommRingCat.ofHom (actualKMSpinPlusWallUActualCartan K))
      (CommRingCat.ofHom (actualKMSpinPlusWallRead K))
      (CommRingCat.ofHom (actualKMSpinPlusWallUOriginalToAmbient K))
      (CommRingCat.ofHom (actualKMSpinPlusWallUAmbientFromBase K)) := by
  let b : OriginalParameters K →+* OldSixthPuHPolynomialRing K := oldSixthPuHBaseScalar K
  let z : OldSixthPuHPolynomialRing K →+* ActualKMSpinPlusWallUAmbientOpen K :=
    actualKMSpinPlusWallOldPolyToAmbient K
  have p := (actualKMSpinPlusWallUAmbient_polynomial_isPushout K).flip
  change IsPushout (CommRingCat.ofHom b) (CommRingCat.ofHom (actualKMSpinPlusWallRead K))
    (CommRingCat.ofHom z) (CommRingCat.ofHom (actualKMSpinPlusWallUAmbientFromBase K)) at p
  have hc : (oldSixthPuHPolynomialEquiv K).toRingHom.comp (actualKMSpinPlusWallUActualCartan K) =
      oldSixthPuHBaseScalar K :=
    oldSixthPuHPolynomialEquiv_exact_Cartan K
  rw [actualKMSpinPlusWallUOriginalToAmbient_factor]
  exact originalOrigin_reindex_pushout_left
    (A := OriginalParameters K) (B := OldSixthPuHPolynomialRing K) (C := ActualKMSpinPlusWallBase K)
    (D := ActualKMSpinPlusWallUAmbientOpen K) (E := OldUPrincipal K)
    (oldSixthPuHPolynomialEquiv K) (actualKMSpinPlusWallUActualCartan K)
    b (actualKMSpinPlusWallRead K) z
    (actualKMSpinPlusWallUAmbientFromBase K) p hc

theorem actualKMSpinPlusWallUOriginalAmbient_isPushout :
    IsPushout (CommRingCat.ofHom (actualKMSpinPlusWallRead K))
      (CommRingCat.ofHom (actualKMSpinPlusWallUActualCartan K))
      (CommRingCat.ofHom (actualKMSpinPlusWallUAmbientFromBase K))
      (CommRingCat.ofHom (actualKMSpinPlusWallUOriginalToAmbient K)) :=
  (actualKMSpinPlusWallUOriginalAmbient_preflip K).flip

theorem actualKMSpinPlusWallUOriginalToAmbient_read (a : OldUBase K) :
    actualKMSpinPlusWallUOriginalToAmbient K (oldUBaseToPu K a) =
      algebraMap (ActualKMSpinPlusWallUPlane K) (ActualKMSpinPlusWallUAmbientOpen K)
        (actualKMSpinPlusWallUPlaneRead K a) := by
  change actualKMSpinPlusWallOldPolyToAmbient K
      (oldSixthPuHLocalizationEquiv K (oldUPuEliminationEquiv K (oldUBaseToPu K a))) = _
  rw [oldUPuElimination_read, oldSixthPuHLocalizationEquiv_read]
  exact localizeAlong_read (actualKMSpinPlusWallUAmbientSpecialize K) (oldSixthPuHDenominator K)
    (oldUBase_polynomial_over_originalB K a)

#print axioms actualKMSpinPlusWallUOriginalAmbient_isPushout
#print axioms actualKMSpinPlusWallUOriginalToAmbient_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
