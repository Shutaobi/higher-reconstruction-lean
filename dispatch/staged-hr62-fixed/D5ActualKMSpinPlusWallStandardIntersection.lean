import D5ActualKMSpinPlusWallSourceAffineIntersection
import D5ActualKMSpinPlusWallOpenGluingToOriginal
import D5ActualOrdinaryReciprocalLineScheme

/-! Preserve the very same two mixed wall legs while moving their
source overlap into the ordinary-coordinate relative projective line. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K]

abbrev ActualKMSpinPlusWallStandardLine := NativeOrdinaryReciprocalLine (ActualKMSpinPlusWallBase K)

def actualKMSpinPlusWallStandardLeft : ActualKMSpinPlusUHalf K ⟶ ActualKMSpinPlusWallStandardLine K :=
  exactPrincipalSpec (actualKMSpinPlusWallUSixthDenom K) ≫
    nativeOrdinaryReciprocalLineIncl (ActualKMSpinPlusWallBase K) false

def actualKMSpinPlusWallStandardRight : ActualKMSpinPlusVHalf K ⟶ ActualKMSpinPlusWallStandardLine K :=
  nativeOrdinaryReciprocalLineIncl (ActualKMSpinPlusWallBase K) true

instance actualKMSpinPlusWallStandardLeft_open : IsOpenImmersion (actualKMSpinPlusWallStandardLeft K) := by
  letI := exactPrincipalSpec_open (actualKMSpinPlusWallUSixthDenom K)
  letI := nativeOrdinaryReciprocalLineIncl_open (ActualKMSpinPlusWallBase K) false
  exact inferInstanceAs (IsOpenImmersion (exactPrincipalSpec (actualKMSpinPlusWallUSixthDenom K) ≫ nativeOrdinaryReciprocalLineIncl (ActualKMSpinPlusWallBase K) false))

instance actualKMSpinPlusWallStandardRight_open : IsOpenImmersion (actualKMSpinPlusWallStandardRight K) :=
  nativeOrdinaryReciprocalLineIncl_open (ActualKMSpinPlusWallBase K) true

theorem actualKMSpinPlusWallStandard_exactIntersection :
    IsPullback (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K)
      (actualKMSpinPlusWallStandardLeft K) (actualKMSpinPlusWallStandardRight K) := by
  let B := ActualKMSpinPlusWallBase K
  let a := exactSpecMap (actualKMSpinPlusWallMixedFromOrdinaryLaurent K)
  have ha : a ≫ nativeOrdinaryLineInverseSpec B = actualKMSpinPlusWallSourceRight K := by
    simpa only [a, nativeOrdinaryLineInverseSpec, actualKMSpinPlusWallSourceRight, exactSpecMap,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
      congrArg (fun f : Polynomial B →+* ActualKMSpinPlusWallUMixed K => Spec.map (CommRingCat.ofHom f))
        (actualKMSpinPlusWallVLineToMixed_factors K)
  have h := (actualKMSpinPlusWallMixed_affine_isPullback K).flip.paste_horiz
    (nativeOrdinaryReciprocalLine_isPullback B).flip
  change IsPullback (a ≫ nativeOrdinaryLineInverseSpec B) (actualKMSpinPlusWallSourceLeft K)
    (actualKMSpinPlusWallStandardRight K) (actualKMSpinPlusWallStandardLeft K) at h
  rw [ha] at h
  exact h.flip

#print axioms actualKMSpinPlusWallStandard_exactIntersection
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
