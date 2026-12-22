import HROriginalKMMarkedP1Reciprocal
import HROriginalKMTwoChartMap

/-! Native relative projective line, obtained from the two actual standard
affine charts attached by a reciprocal map on the distinguished open.
The result includes the scheme pullback for its two named charts, not
only the equality of the underlying sets. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (R : Type u) [CommRing R]

abbrev lineBase : Scheme.{u} := Spec (CommRingCat.of R)
abbrev lineAffine : Scheme.{u} := Spec (CommRingCat.of (LineAffineRing R))
abbrev lineCommon : Scheme.{u} := Spec (CommRingCat.of (LineCommonRing R))

def lineAffineToBase : lineAffine R ⟶ lineBase R :=
  exactSpecMap (MvPolynomial.C : R →+* LineAffineRing R)

def lineLeft : lineCommon R ⟶ lineAffine R :=
  exactPrincipalSpec (lineX R)

def lineRight : lineCommon R ⟶ lineAffine R :=
  exactSpecMap (lineOtherRead R)

instance lineLeft_isOpen : IsOpenImmersion (lineLeft R) :=
  exactPrincipalSpec_open (lineX R)

instance lineRight_isOpen : IsOpenImmersion (lineRight R) :=
  exactSpec_principalOpen (lineOtherRead R) (lineX R) (lineCommonFlipEquiv R)
    (lineCommonFlipEquiv_comp R)

theorem lineOverlap_base :
    lineLeft R ≫ lineAffineToBase R = lineRight R ≫ lineAffineToBase R := by
  have h : (lineCommonRead R).comp (MvPolynomial.C : R →+* LineAffineRing R) =
      (lineOtherRead R).comp MvPolynomial.C := by
    apply RingHom.ext
    intro t
    exact (lineOtherRead_scalar R t).symm
  change exactSpecMap (lineCommonRead R) ≫ exactSpecMap (MvPolynomial.C : R →+* LineAffineRing R) =
    exactSpecMap (lineOtherRead R) ≫ exactSpecMap (MvPolynomial.C : R →+* LineAffineRing R)
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

abbrev markedP1 : Scheme.{u} := glued (lineLeft R) (lineRight R)

def lineInclude : Bool → (lineAffine R ⟶ markedP1 R)
  | false => includeChart (lineLeft R) (lineRight R) false
  | true => includeChart (lineLeft R) (lineRight R) true

theorem lineInclude_isOpen (b : Bool) : IsOpenImmersion (lineInclude R b) := by
  cases b
  · exact includeChart_open (lineLeft R) (lineRight R) false
  · exact includeChart_open (lineLeft R) (lineRight R) true

theorem lineOverlap_agrees :
    lineLeft R ≫ lineInclude R false = lineRight R ≫ lineInclude R true :=
  (common_chart_agrees (lineLeft R) (lineRight R) false).trans
    (common_chart_agrees (lineLeft R) (lineRight R) true).symm

theorem lineChart_pair :
    IsPullback (lineLeft R) (lineRight R) (lineInclude R false) (lineInclude R true) :=
  exact_intersection (lineLeft R) (lineRight R)

theorem lineChart_cover (x : markedP1 R) :
    ∃ (b : Bool) (y : lineAffine R), (lineInclude R b).base y = x := by
  obtain ⟨b, y, hy⟩ := charts_cover (lineLeft R) (lineRight R) x
  cases b
  · exact ⟨false, y, hy⟩
  · exact ⟨true, y, hy⟩

def lineToBase : markedP1 R ⟶ lineBase R :=
  descend (lineLeft R) (lineRight R) (lineAffineToBase R) (lineAffineToBase R) (lineOverlap_base R)

theorem lineInclude_toBase (b : Bool) :
    lineInclude R b ≫ lineToBase R = lineAffineToBase R := by
  cases b
  · exact descend_left _ _ _ _ _
  · exact descend_right _ _ _ _ _

#print axioms lineOverlap_base
#print axioms lineInclude_isOpen
#print axioms lineChart_pair
#print axioms lineChart_cover
#print axioms lineInclude_toBase

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
