import D5ActualOrdinaryNativeRelativeLineLaurentEquiv
import HROriginalKMTwoChartGlue

/-! The ordinary polynomial coordinates of the genuine standard
reciprocal line, with actual scheme overlap and both chart inclusions. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (R : Type u) [CommRing R]

def nativeOrdinaryLinePositiveSpec :=
  exactPrincipalSpec (Polynomial.X : Polynomial R)

def nativeOrdinaryLineInverseSpec :=
  exactSpecMap (nativeOrdinaryLineInverseRead R)

instance nativeOrdinaryLinePositiveSpec_open : IsOpenImmersion (nativeOrdinaryLinePositiveSpec R) :=
  exactPrincipalSpec_open (Polynomial.X : Polynomial R)

instance nativeOrdinaryLineInverseSpec_open : IsOpenImmersion (nativeOrdinaryLineInverseSpec R) :=
  nativeOrdinaryLineInverseRead_open R

abbrev NativeOrdinaryReciprocalLine :=
  glued (nativeOrdinaryLinePositiveSpec R) (nativeOrdinaryLineInverseSpec R)

abbrev nativeOrdinaryReciprocalLineIncl :=
  includeChart (nativeOrdinaryLinePositiveSpec R) (nativeOrdinaryLineInverseSpec R)

theorem nativeOrdinaryReciprocalLineIncl_open (b : Bool) :
    IsOpenImmersion (nativeOrdinaryReciprocalLineIncl R b) :=
  includeChart_open (nativeOrdinaryLinePositiveSpec R) (nativeOrdinaryLineInverseSpec R) b

theorem nativeOrdinaryReciprocalLine_covers (x : NativeOrdinaryReciprocalLine R) :
    ∃ b y, (nativeOrdinaryReciprocalLineIncl R b).base y = x :=
  charts_cover (nativeOrdinaryLinePositiveSpec R) (nativeOrdinaryLineInverseSpec R) x

theorem nativeOrdinaryReciprocalLine_isPullback :
    IsPullback (nativeOrdinaryLinePositiveSpec R) (nativeOrdinaryLineInverseSpec R)
      (nativeOrdinaryReciprocalLineIncl R false) (nativeOrdinaryReciprocalLineIncl R true) :=
  exact_intersection (nativeOrdinaryLinePositiveSpec R) (nativeOrdinaryLineInverseSpec R)

#print axioms nativeOrdinaryReciprocalLineIncl_open
#print axioms nativeOrdinaryReciprocalLine_covers
#print axioms nativeOrdinaryReciprocalLine_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
