import HROriginalKMPrincipalRingScheme
import D5GeoKMNamedNativePivot34Localizations

/-! The named third and fourth charts, with the original adjacent principal
opens: q₃ on the third chart and p₄ on the fourth. The overlap isomorphism is
the Spec of the independently constructed original adjacent ring isomorphism. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMNamedA34SpecOpens

open HROriginalKMPrincipalRingScheme
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance namedA34ThirdRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance namedA34FourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)

local instance namedA34ThirdAction : DistribMulAction (ThirdPivot c i) (ThirdPivot c i) :=
  (@Semiring.toModule (ThirdPivot c i) (Ideal.Quotient.semiring (thirdPivotIdeal c i))).toDistribMulAction
local instance namedA34FourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (@Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))).toDistribMulAction

abbrev namedA34ThirdChart : Scheme.{u} := Spec (CommRingCat.of (ThirdPivot c i))
abbrev namedA34FourthChart : Scheme.{u} := Spec (CommRingCat.of (FourthPivot c i))
abbrev namedA34ThirdOverlap : Scheme.{u} := Spec (CommRingCat.of (ThirdNextOpen c i))
abbrev namedA34FourthOverlap : Scheme.{u} := Spec (CommRingCat.of (FourthPreviousOpen c i))

def namedA34ThirdLeg : namedA34ThirdOverlap c i ⟶ namedA34ThirdChart c i :=
  exactSpecMap (two34Open c i)

def namedA34FourthLeg : namedA34FourthOverlap c i ⟶ namedA34FourthChart c i :=
  exactSpecMap (three34Open c i)

theorem namedA34ThirdLeg_principal :
    namedA34ThirdLeg c i = exactPrincipalSpec (thirdPivotQ c i) := rfl

theorem namedA34FourthLeg_principal :
    namedA34FourthLeg c i = exactPrincipalSpec (fourthPivotP c i) := rfl

theorem namedA34ThirdLeg_open : IsOpenImmersion (namedA34ThirdLeg c i) :=
  exactPrincipalSpec_open (thirdPivotQ c i)

theorem namedA34FourthLeg_open : IsOpenImmersion (namedA34FourthLeg c i) :=
  exactPrincipalSpec_open (fourthPivotP c i)

theorem namedA34ThirdLeg_range :
    Set.range (namedA34ThirdLeg c i).base =
      (PrimeSpectrum.basicOpen (thirdPivotQ c i) : Set (PrimeSpectrum (ThirdPivot c i))) :=
  exactPrincipalSpec_range (thirdPivotQ c i)

theorem namedA34FourthLeg_range :
    Set.range (namedA34FourthLeg c i).base =
      (PrimeSpectrum.basicOpen (fourthPivotP c i) : Set (PrimeSpectrum (FourthPivot c i))) :=
  exactPrincipalSpec_range (fourthPivotP c i)

def namedA34OverlapIso : namedA34FourthOverlap c i ≅ namedA34ThirdOverlap c i :=
  exactSpecRingEquiv (actual_adjacent34_overlap c i)

theorem namedA34OverlapIso_hom :
    (namedA34OverlapIso c i).hom = exactSpecMap (actual_adjacent34_overlap c i).toRingHom := rfl

theorem namedA34OverlapIso_inv :
    (namedA34OverlapIso c i).inv =
      exactSpecMap (actual_adjacent34_overlap c i).symm.toRingHom := rfl

#print axioms namedA34ThirdLeg_open
#print axioms namedA34FourthLeg_open
#print axioms namedA34ThirdLeg_range
#print axioms namedA34FourthLeg_range
#print axioms namedA34OverlapIso_hom
#print axioms namedA34OverlapIso_inv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMNamedA34SpecOpens
