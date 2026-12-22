import D5ActualKMSpinPlusWallV2AmbientRead
import HROriginalKMNativeFreePolynomialBaseChange
import HROriginalKMSecondChartOriginalSurfaceRing

/-! Freeze the genuine original V₂ polynomial coordinates and both
scalar arrows before transporting the actual free polynomial pushout. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual HROriginalKMOriginalCartanBase HROriginalSecondChartOriginalSurface
open HROriginalKMMarkedAffineProduct HROriginalKMNativeSpecPushout
universe u
variable (K : Type u) [Field K]

local instance actualKMSpinPlusV2PushoutAlgebra :
    Algebra (OriginalResidualBase K) (EAt K 2) :=
  (originalResidualBScalar K 2).toAlgebra

abbrev ActualKMSpinPlusWallVPlane := MvPolynomial Bool (ActualKMSpinPlusWallBase K)

def actualKMSpinPlusWallV2ActualCartan : OriginalParameters K →+* EAt K 2 :=
  (originalPivotSurfaceScalar K 2).comp (originalBToSurface K)

def actualKMSpinPlusWallV2PolynomialEquiv : EAt K 2 ≃+* OriginalResidualPolynomial K :=
  (originalResidualPolynomialEquiv K 2).toRingEquiv

def actualKMSpinPlusWallV2PolynomialRead :
    OriginalResidualPolynomial K →+* ActualKMSpinPlusWallVPlane K :=
  MvPolynomial.map (actualKMSpinPlusWallRead K)

theorem actualKMSpinPlusWallV2Cartan_exact :
    (actualKMSpinPlusWallV2PolynomialEquiv K).toRingHom.comp (actualKMSpinPlusWallV2ActualCartan K) =
      (MvPolynomial.C : OriginalParameters K →+* OriginalResidualPolynomial K) := by
  change (originalResidualPolynomialEquiv K 2).toRingHom.comp (actualKMSpinPlusWallV2ActualCartan K) = _
  rw [actualKMSpinPlusWallV2ActualCartan, originalPivotSurfaceScalar_Cartan]
  exact RingHom.ext (fun a => (originalResidualPolynomialEquiv K 2).commutes a)

theorem actualKMSpinPlusWallV2AmbientRead_factor :
    actualKMSpinPlusWallV2AmbientRead K =
      (actualKMSpinPlusWallV2PolynomialRead K).comp (actualKMSpinPlusWallV2PolynomialEquiv K).toRingHom :=
  rfl

theorem actualKMSpinPlusWallV2PolynomialIsPushout :
    IsPushout (CommRingCat.ofHom (MvPolynomial.C : OriginalParameters K →+* OriginalResidualPolynomial K))
      (CommRingCat.ofHom (actualKMSpinPlusWallRead K))
      (CommRingCat.ofHom (actualKMSpinPlusWallV2PolynomialRead K))
      (CommRingCat.ofHom (MvPolynomial.C : ActualKMSpinPlusWallBase K →+* ActualKMSpinPlusWallVPlane K)) :=
  freePolynomial_baseChange_isPushout Bool (actualKMSpinPlusWallRead K)

#print axioms actualKMSpinPlusWallV2Cartan_exact
#print axioms actualKMSpinPlusWallV2AmbientRead_factor
#print axioms actualKMSpinPlusWallV2PolynomialIsPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
