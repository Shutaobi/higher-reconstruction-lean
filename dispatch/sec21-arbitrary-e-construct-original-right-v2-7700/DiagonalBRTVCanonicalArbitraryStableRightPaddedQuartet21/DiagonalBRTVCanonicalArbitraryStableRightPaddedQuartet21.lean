import HigherReconstruction.DiagonalBRTVCanonicalConstructedProjectiveQuartetFromNamed31
import HigherReconstruction.DiagonalSelectedTwIntrinsic

/-! On the actual arbitrary stable witness e, build the right padded
packet using the ring-only data of the given left packet. Construct
the literal right quotient, perfect localization and Coker map lifting;
do not transport any of those three right-side structures by renaming. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre BRTV.Hyperbolic
open BRTV.BoundedCoh BRTV.KoszulBounded31 BRTV.SYStalk.OmegaCup31

universe u

private def constructedRightQuartetFromSameRingRank21
    {k I J R : Type u} [Field k] [Fintype I] [Fintype J]
    [CommRing R] [Algebra k R] [hRing : IsLocalRing R]
    {F : _root_.HigherReconstruction.FormalDiagonalHessian.P k I}
    {G : _root_.HigherReconstruction.FormalDiagonalHessian.P k J}
    {s : Fibre k R F} (t : Fibre k R G)
    (p : ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R) (F:=F) s)
    (hcard : Fintype.card J = Fintype.card I) (a : Affine G) :
    ConstructedProjectiveQuartetInputs31 (k:=k) (I:=J) (R:=R) (F:=G) t := by
  let Q : NativeAllKoszulPerfectFree31 t := nativeAllKoszulConstructedPerfect31 t
  have hMap : NativeBoundedProjectiveQAcHomOnto31 R :=
    nativeBoundedProjectiveQAcHomOnto_of_Stacks0649_31 p.lifting
  have hPerfect : NativeAllKoszulPublishedPerfectOnly31 t Q :=
    nativeAllKoszulConstructedPerfectOnly_of_exactRepresentedImage31 t
      (actualKoszulCohsConstructedFirstLiteral31 G) a
      (actualKoszulCohsConstructedFirstLiteral_isLocalization31 G p.drinfeld)
      (nativeAllKoszulLiftHZeroToFirst_isLocalization31 G) p.drinfeld hMap
  have hOn : SecondDerivedEntryCokMapsOnto31 k t :=
    secondDerivedEntryCokMapsOnto_of_literalStacks0649_31 k t a p.lifting
  exact {
    Q := Q
    drinfeld := p.drinfeld
    lifting := p.lifting
    allPerfect := nativeAllKoszulPublishedVerdier_of_perfect31 t Q hPerfect
    cw := p.cw
    d := p.d
    cardEq := hcard.trans p.cardEq
    cover := p.cover
    onto := hOn }

abbrev canonicalArbitraryPadLocal21
    {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    (f : _root_.HigherReconstruction.FormalDiagonalHessian.P k I)
    (h : f ∈ IsLocalRing.maximalIdeal (_root_.HigherReconstruction.FormalDiagonalHessian.P k I)^2)
    (m : ℕ) : IsLocalRing (rings f m) := by
  have hp : iterate f m ∈
      IsLocalRing.maximalIdeal (_root_.HigherReconstruction.FormalDiagonalHessian.P k (Extra I m))^2 :=
    iterate_sq (F:=f) h m
  exact Split.quotient_local (iterate f m) hp

variable {k I J R S : Type} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

def canonicalRightPaddedQuartetOfChosenStableLeft21
    (E : Equation k I R) (F : Equation k J S) {m n : ℕ}
    (e : rings E.F m ≃ₐ[k] rings F.F n)
    (pL :
      letI : IsLocalRing (rings E.F m) := canonicalArbitraryPadLocal21 E.F E.sing m
      ConstructedProjectiveQuartetInputs31
        (Fibre.ofEquiv (F := iterate E.F m) (AlgEquiv.refl : rings E.F m ≃ₐ[k] rings E.F m))) :
    letI : IsLocalRing (rings E.F m) := canonicalArbitraryPadLocal21 E.F E.sing m
    ConstructedProjectiveQuartetInputs31 (Fibre.ofEquiv (F := iterate F.F n) e) := by
  letI : IsLocalRing (rings E.F m) := canonicalArbitraryPadLocal21 E.F E.sing m
  have hcard : Fintype.card (Extra J n) = Fintype.card (Extra I m) := by
    rw [extra_card, extra_card]
    exact (E.ring_balance F e).symm
  exact constructedRightQuartetFromSameRingRank21
    (k:=k) (I:=Extra I m) (J:=Extra J n) (R:=rings E.F m)
    (F:=iterate E.F m) (G:=iterate F.F n)
    (s:=Fibre.ofEquiv (F := iterate E.F m) (AlgEquiv.refl : rings E.F m ≃ₐ[k] rings E.F m))
    (Fibre.ofEquiv (F := iterate F.F n) e) pL hcard (affine (iterate_nz F.nz n))

#print axioms canonicalRightPaddedQuartetOfChosenStableLeft21
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end
