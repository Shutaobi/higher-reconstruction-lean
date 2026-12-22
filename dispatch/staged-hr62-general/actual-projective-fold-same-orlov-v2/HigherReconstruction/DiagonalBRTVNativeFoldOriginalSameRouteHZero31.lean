import HigherReconstruction.DiagonalBRTVNativeKoszulFoldLiteralHZeroFunctor31
import HigherReconstruction.DiagonalBRTVOriginalOrlovSameRouteLiteralHZero31

/-! Pull back the same chosen Orlov normalization along native Fold.
The other side is evaluated on the original cokernel map of each
actual strict K arrow. No new realization of the route is postulated. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita KoszulBounded31
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
set_option maxRecDepth 4700


def nativeFoldOriginalSameRouteIso31 (N : OriginalOrlovEntryNormalization31 U nz) :
    (nativeFoldLiteralHZeroFunctor31 A.normalized.potential) ⋙ originalOrlovLiteralInverseH031 U nz ≅
      (nativeFoldLiteralHZeroFunctor31 A.normalized.potential) ⋙ originalLiteralProjectionFunctor31 U nz :=
  NatIso.ofComponents (fun X => (originalOrlovLiteralCokerIso31 U nz N).app ((nativeFoldLiteralHZeroFunctor31 A.normalized.potential).obj X))
    (fun {X Y} f => (originalOrlovLiteralCokerIso31 U nz N).hom.naturality ((nativeFoldLiteralHZeroFunctor31 A.normalized.potential).map f))

theorem nativeFoldOriginalSameRoute_read31 (N : OriginalOrlovEntryNormalization31 U nz)
    {X Y : ProjectiveStage31 A.normalized.potential} (f : X ⟶ Y) :
    ((nativeFoldLiteralHZeroFunctor31 A.normalized.potential) ⋙ originalOrlovLiteralInverseH031 U nz).map f ≫
      (nativeFoldOriginalSameRouteIso31 U nz N).hom.app Y =
        (nativeFoldOriginalSameRouteIso31 U nz N).hom.app X ≫
          U.singular.coh.fromMap
            (M:=(Source.presentation A e).entryCok (foldLiteralLabel31 X.base X.projective).down)
            (N:=(Source.presentation A e).entryCok (foldLiteralLabel31 Y.base Y.projective).down)
            ((Source.presentation A e).onLiteralClosedCoker31
              (foldLiteralClosed31 X.projective Y.projective (show X.base ⟶ Y.base from f))) := by
  let H := (nativeFoldLiteralHZeroFunctor31 A.normalized.potential) ⋙ originalLiteralProjectionFunctor31 U nz
  let j := nativeFoldOriginalSameRouteIso31 U nz N
  let x := foldLiteralClosed31 X.projective Y.projective (show X.base ⟶ Y.base from f)
  have hread : H.map f =
      U.singular.coh.fromMap
        (M:=(Source.presentation A e).entryCok (foldLiteralLabel31 X.base X.projective).down)
        (N:=(Source.presentation A e).entryCok (foldLiteralLabel31 Y.base Y.projective).down)
        ((Source.presentation A e).onLiteralClosedCoker31 x) :=
    originalLiteralProjectionFunctor_read31 U nz x
  exact (j.hom.naturality f).trans (congrArg (fun z : H.obj X ⟶ H.obj Y => j.hom.app X ≫ z) hread)

#print axioms nativeFoldOriginalSameRouteIso31
#print axioms nativeFoldOriginalSameRoute_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
