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

theorem actualKMSpinPlusWallUOriginalAmbient_isPushout :
    IsPushout (CommRingCat.ofHom (actualKMSpinPlusWallRead K))
      (CommRingCat.ofHom (actualKMSpinPlusWallUActualCartan K))
      (CommRingCat.ofHom (actualKMSpinPlusWallUAmbientFromBase K))
      (CommRingCat.ofHom (actualKMSpinPlusWallUOriginalToAmbient K)) :=
  (originalOrigin_reindex_pushout_left
    (A := OriginalParameters K) (B := OldSixthPuHPolynomialRing K) (C := ActualKMSpinPlusWallBase K)
    (D := ActualKMSpinPlusWallUAmbientOpen K) (E := OldUPrincipal K)
    (oldSixthPuHPolynomialEquiv K) (actualKMSpinPlusWallUActualCartan K)
    (oldSixthPuHBaseScalar K) (actualKMSpinPlusWallRead K) (actualKMSpinPlusWallOldPolyToAmbient K)
    (actualKMSpinPlusWallUAmbientFromBase K) (actualKMSpinPlusWallUAmbient_polynomial_isPushout K).flip
    (oldSixthPuHPolynomialEquiv_exact_Cartan K)).flip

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
