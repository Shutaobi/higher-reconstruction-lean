import D5ActualKMSpinPlusWallV2AmbientRead
import D5ActualIndependentOldOriginPullbackCompare
import HROriginalKMNativeFreePolynomialBaseChange
import HROriginalKMSecondChartOriginalSurfaceRing

/-! The actual original V₂ affine chart after the literal fifth
Cartan wall base change, by the free polynomial pushout on
the original EAt, not by an unrelated newly chosen plane. -/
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

private theorem actualKMSpinPlusWallV2Cartan_exact :
    (originalResidualPolynomialEquiv K 2).toRingHom.comp (actualKMSpinPlusWallV2ActualCartan K) =
      (MvPolynomial.C : OriginalParameters K →+* OriginalResidualPolynomial K) := by
  rw [actualKMSpinPlusWallV2ActualCartan, originalPivotSurfaceScalar_Cartan]
  exact RingHom.ext (fun a => (originalResidualPolynomialEquiv K 2).commutes a)

theorem actualKMSpinPlusWallV2Ambient_isPushout :
    IsPushout (CommRingCat.ofHom (actualKMSpinPlusWallRead K))
      (CommRingCat.ofHom (actualKMSpinPlusWallV2ActualCartan K))
      (CommRingCat.ofHom (MvPolynomial.C : ActualKMSpinPlusWallBase K →+* ActualKMSpinPlusWallVPlane K))
      (CommRingCat.ofHom (actualKMSpinPlusWallV2AmbientRead K)) := by
  let ρ := actualKMSpinPlusWallRead K
  let z : OriginalResidualPolynomial K →+* ActualKMSpinPlusWallVPlane K := MvPolynomial.map ρ
  have P : IsPushout (CommRingCat.ofHom (MvPolynomial.C : OriginalParameters K →+* OriginalResidualPolynomial K))
      (CommRingCat.ofHom ρ) (CommRingCat.ofHom z)
      (CommRingCat.ofHom (MvPolynomial.C : ActualKMSpinPlusWallBase K →+* ActualKMSpinPlusWallVPlane K)) :=
    freePolynomial_baseChange_isPushout Bool ρ
  exact (originalOrigin_reindex_pushout_left
    (A := OriginalParameters K) (B := OriginalResidualPolynomial K) (C := ActualKMSpinPlusWallBase K)
    (D := ActualKMSpinPlusWallVPlane K) (E := EAt K 2)
    (originalResidualPolynomialEquiv K 2).toRingEquiv (actualKMSpinPlusWallV2ActualCartan K)
    (MvPolynomial.C : OriginalParameters K →+* OriginalResidualPolynomial K) ρ z
    (MvPolynomial.C : ActualKMSpinPlusWallBase K →+* ActualKMSpinPlusWallVPlane K)
    P (actualKMSpinPlusWallV2Cartan_exact K)).flip

#print axioms actualKMSpinPlusWallV2Cartan_exact
#print axioms actualKMSpinPlusWallV2Ambient_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
