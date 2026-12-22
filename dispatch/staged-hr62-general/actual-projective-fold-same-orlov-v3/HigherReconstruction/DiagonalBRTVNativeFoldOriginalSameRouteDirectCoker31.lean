import HigherReconstruction.DiagonalBRTVNativeFoldOriginalSameRouteHZero31
import HigherReconstruction.DiagonalBRTVNativeFoldOriginalDirectCokerHZero31

/-! The chosen original inverse, evaluated on the genuine Fold of
a strict native K arrow, agrees with its direct ordinary cokernel
in the same S. The old normalization is an explicit input, not
deduced from objectwise matches. -/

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

private abbrev nativeFoldLiteralOldOrlovRail31 :
    ProjectiveStage31 A.normalized.potential ⥤ Table.OriginalHZeroObj31 U.singular.model.dg :=
  nativeFoldLiteralHZeroFunctor31 A.normalized.potential ⋙ originalOrlovLiteralInverseH031 U nz

def nativeFoldOriginalSameRouteDirectIso31 (N : OriginalOrlovEntryNormalization31 U nz) :
    nativeFoldLiteralOldOrlovRail31 U nz ≅ nativeFoldDirectCokHZeroFunctor31 U nz :=
  (nativeFoldOriginalSameRouteIso31 U nz N).trans (nativeFoldLiteralToDirectIso31 U nz)

theorem nativeFoldOriginalSameRouteDirect_read31 (N : OriginalOrlovEntryNormalization31 U nz)
    {X Y : ProjectiveStage31 A.normalized.potential} (f : X ⟶ Y) :
    (nativeFoldLiteralOldOrlovRail31 U nz).map f ≫
        (nativeFoldOriginalSameRouteDirectIso31 U nz N).hom.app Y =
      (nativeFoldOriginalSameRouteDirectIso31 U nz N).hom.app X ≫
        nativeFoldDirectCokHZeroArrow31 U f :=
  (nativeFoldOriginalSameRouteDirectIso31 U nz N).hom.naturality f

#print axioms nativeFoldOriginalSameRouteDirectIso31
#print axioms nativeFoldOriginalSameRouteDirect_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
