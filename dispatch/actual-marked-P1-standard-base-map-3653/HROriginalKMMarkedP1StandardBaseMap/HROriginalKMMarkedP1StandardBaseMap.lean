import HROriginalKMMarkedP1CoefficientNatural
import HROriginalKMMarkedP1BaseChange

/-! The same two-chart projective line functor under a specified
coefficient map. Both displayed chart and common-open arrows are
constructed on the original reciprocal coordinate. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable {R B : Type u} [CommRing R] [CommRing B] (s : R →+* B)

def lineStdAffineMap : lineAffine B ⟶ lineAffine R :=
  exactSpecMap (lineAffineBaseMap s)

def lineStdCommonMap : lineCommon B ⟶ lineCommon R :=
  exactSpecMap (lineCommonBaseMap s)

theorem lineStdAffineMap_toBase :
    lineStdAffineMap s ≫ lineAffineToBase R = lineAffineToBase B ≫ exactSpecMap s := by
  have h : (lineAffineBaseMap s).comp (MvPolynomial.C : R →+* LineAffineRing R) =
      (MvPolynomial.C : B →+* LineAffineRing B).comp s := by
    apply RingHom.ext
    intro x
    exact MvPolynomial.map_C _ _
  simp only [lineStdAffineMap, lineAffineToBase, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem lineStdCommonMap_left :
    lineLeft B ≫ lineStdAffineMap s = lineStdCommonMap s ≫ lineLeft R := by
  change exactSpecMap (lineCommonRead B) ≫ exactSpecMap (lineAffineBaseMap s) =
    exactSpecMap (lineCommonBaseMap s) ≫ exactSpecMap (lineCommonRead R)
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, lineCommonBaseMap_left]

theorem lineStdCommonMap_right :
    lineRight B ≫ lineStdAffineMap s = lineStdCommonMap s ≫ lineRight R := by
  simp only [lineRight, lineStdAffineMap, lineStdCommonMap, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, lineCommonBaseMap_right]

def lineStandardBaseChangeMap : markedP1 B ⟶ markedP1 R :=
  map (lineLeft B) (lineRight B) (lineLeft R) (lineRight R) (lineStdCommonMap s)
    (lineStdAffineMap s) (lineStdAffineMap s) (lineStdCommonMap_left s) (lineStdCommonMap_right s)

theorem lineStandardBaseChangeMap_chart (a : Bool) :
    lineInclude B a ≫ lineStandardBaseChangeMap s = lineStdAffineMap s ≫ lineInclude R a := by
  cases a
  · exact map_left _ _ _ _ _ _ _ _ _
  · exact map_right _ _ _ _ _ _ _ _ _

theorem lineStandardBaseChangeMap_toBase :
    lineStandardBaseChangeMap s ≫ lineToBase R = lineToBase B ≫ exactSpecMap s := by
  apply (markedP1StdCover B).hom_ext
  intro a
  change lineInclude B a ≫ (lineStandardBaseChangeMap s ≫ lineToBase R) =
    lineInclude B a ≫ (lineToBase B ≫ exactSpecMap s)
  rw [← Category.assoc, ← Category.assoc, lineStandardBaseChangeMap_chart, lineInclude_toBase,
    Category.assoc, lineInclude_toBase, lineStdAffineMap_toBase]

#print axioms lineStdCommonMap_left
#print axioms lineStdCommonMap_right
#print axioms lineStandardBaseChangeMap_chart
#print axioms lineStandardBaseChangeMap_toBase
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
