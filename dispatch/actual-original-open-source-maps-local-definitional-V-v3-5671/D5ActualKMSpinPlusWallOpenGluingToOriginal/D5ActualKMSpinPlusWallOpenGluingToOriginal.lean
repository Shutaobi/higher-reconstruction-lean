import D5ActualKMSpinPlusWallSourceOpenMaps
import D5ActualKMSpinPlusWallMixedSchemeAgreement
import HROriginalKMTwoChartMap

/-! Glue the two actual spin-plus source opens and their checked
scheme legs into the original six-chart resolution. Identification
of this explicit reciprocal gluing with standard relative P¹ is
a separate cover comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme HROriginalSecondSixthGlue
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K]

abbrev ActualKMSpinPlusUHalf := Spec (CommRingCat.of (ActualKMSpinPlusWallUSixthOpen K))
abbrev ActualKMSpinPlusVHalf := Spec (CommRingCat.of (Polynomial (ActualKMSpinPlusWallBase K)))
abbrev ActualKMSpinPlusMixedHalf := Spec (CommRingCat.of (ActualKMSpinPlusWallUMixed K))

def actualKMSpinPlusWallSourceLeft : ActualKMSpinPlusMixedHalf K ⟶ ActualKMSpinPlusUHalf K :=
  exactSpecMap (actualKMSpinPlusWallUOpenToMixed K)

def actualKMSpinPlusWallSourceRight : ActualKMSpinPlusMixedHalf K ⟶ ActualKMSpinPlusVHalf K :=
  exactSpecMap (actualKMSpinPlusWallVLineToMixed K)

instance actualKMSpinPlusWallSourceLeft_open : IsOpenImmersion (actualKMSpinPlusWallSourceLeft K) :=
  actualKMSpinPlusWallUOpenToMixed_isOpen K

instance actualKMSpinPlusWallSourceRight_open : IsOpenImmersion (actualKMSpinPlusWallSourceRight K) :=
  actualKMSpinPlusWallVLineToMixed_isOpen K

abbrev ActualKMSpinPlusWallOpenGluing :=
  glued (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K)

variable [CharZero K]

def actualKMSpinPlusWallUHalfToOriginal : ActualKMSpinPlusUHalf K ⟶ literalSixChartScheme K :=
  exactSpecMap (actualKMSpinPlusWallOriginalUSixthRead K) ≫ literalSixChartIncl K none

def actualKMSpinPlusWallVHalfToOriginal : ActualKMSpinPlusVHalf K ⟶ literalSixChartScheme K :=
  exactSpecMap (actualKMSpinPlusWallPivotRead K) ≫ literalSixChartIncl K (some (2 : Fin 5))

private theorem actualKMSpinPlusWallSourceLegs :
    actualKMSpinPlusWallSourceLeft K ≫ actualKMSpinPlusWallUHalfToOriginal K =
      actualKMSpinPlusWallSourceRight K ≫ actualKMSpinPlusWallVHalfToOriginal K := by
  simpa only [actualKMSpinPlusWallSourceLeft, actualKMSpinPlusWallSourceRight,
    actualKMSpinPlusWallUHalfToOriginal, actualKMSpinPlusWallVHalfToOriginal, exactSpecMap, Category.assoc] using
      actualKMSpinPlusWallOriginalMixedLegs_agree K

def actualKMSpinPlusWallOpenGluingToOriginal : ActualKMSpinPlusWallOpenGluing K ⟶ literalSixChartScheme K :=
  descend (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K)
    (actualKMSpinPlusWallUHalfToOriginal K) (actualKMSpinPlusWallVHalfToOriginal K)
    (actualKMSpinPlusWallSourceLegs K)

theorem actualKMSpinPlusWallOpenGluingToOriginal_left :
    includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) false ≫
      actualKMSpinPlusWallOpenGluingToOriginal K = actualKMSpinPlusWallUHalfToOriginal K :=
  descend_left _ _ _ _ _

theorem actualKMSpinPlusWallOpenGluingToOriginal_right :
    includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) true ≫
      actualKMSpinPlusWallOpenGluingToOriginal K = actualKMSpinPlusWallVHalfToOriginal K :=
  descend_right _ _ _ _ _

#print axioms actualKMSpinPlusWallOpenGluingToOriginal_left
#print axioms actualKMSpinPlusWallOpenGluingToOriginal_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
