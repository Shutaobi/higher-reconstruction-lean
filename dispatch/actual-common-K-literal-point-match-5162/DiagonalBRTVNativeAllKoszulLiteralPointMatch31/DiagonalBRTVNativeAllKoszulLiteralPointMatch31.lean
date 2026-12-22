import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiteralAugIso31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulSelectedStalkIso31
import HigherReconstruction.DiagonalBRTVActualSYReferenceFoldedPV31
import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermCohsFoldIso31

/-! The printed literal fold and the actual residue stalk are
matched in the same common bounded-K quotient. The forward class
is the original two-term augmentation, original parity-coker iso,
and the original alpha, in that order. No named localization is
needed for this particular selected match. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory BoundedCoh BoundedQuotient KoszulBounded31 SYStalk.StalkBounded
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] [Fintype I]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxRecDepth 4700

abbrev nativeAllKoszulLiteralPointProjective31 (hb : Splits F b) :=
  literalTwoTermProjectiveCohs31 (show Z2.Label F from ULift.up (Z2.fold (point hb)))

def nativeAllKoszulLiteralPointIso31 (a : Affine F) (hF : F ≠ 0) :=
  let X : Z2.Label F := ULift.up (Z2.fold (point hb))
  let T := (OriginalCohCat31.stalkFunctor31 R ⋙ nativeKoszulFunctor31 s) ⋙ nativeAllKoszulOrdinaryIngress31 s Q
  nativeAllKoszulLiteralAugIso31 s Q X a ≪≫
    T.mapIso (SYStalk.OmegaCup31.foldedPVCoherentIso31 k s hb) ≪≫
    nativeAllKoszulSelectedStalkIso31 s Q h hb hF

def nativeAllKoszulLiteralPointMatch31 (a : Affine F) (hF : F ≠ 0) :
    Q.dg.Match (nativeKoszulObj31 s (object (Coh.residue R))) (nativeAllKoszulLiteralPointProjective31 hb).val := by
  let i := (nativeAllKoszulLiteralPointIso31 s Q h hb a hF).symm
  exact
    ⟨DiagonalClasses.pick _ 0 i.hom,DiagonalClasses.pick _ 0 i.inv,
      by simpa only [Table.degreeZero,DiagonalClasses.cls_pick] using i.hom_inv_id,
      by simpa only [Table.degreeZero,DiagonalClasses.cls_pick] using i.inv_hom_id⟩

theorem nativeAllKoszulLiteralPointMatch_forward31 (a : Affine F) (hF : F ≠ 0) :
    Table.degreeZero (nativeAllKoszulLiteralPointMatch31 s Q h hb a hF).g =
      (nativeAllKoszulLiteralPointIso31 s Q h hb a hF).hom :=
  DiagonalClasses.cls_pick _

#print axioms nativeAllKoszulLiteralPointProjective31
#print axioms nativeAllKoszulLiteralPointIso31
#print axioms nativeAllKoszulLiteralPointMatch31
#print axioms nativeAllKoszulLiteralPointMatch_forward31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
