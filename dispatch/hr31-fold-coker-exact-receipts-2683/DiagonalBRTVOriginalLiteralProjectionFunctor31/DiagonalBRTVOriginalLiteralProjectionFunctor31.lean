import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerFunctor31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! The actual literal MF H⁰ category acts on the original S model by
the original cokernel projection. This packages the verified original
maps; it does not claim equivalence or identify the chosen Orlov path. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
set_option maxRecDepth 4700
private abbrev originalLiteralProjectionTable31 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (ordinary F).model.dg

def originalLiteralProjectionFunctor31 :
    Table.OriginalHZeroObj31 (originalLiteralProjectionTable31 A.normalized.potential) ⥤ Table.OriginalHZeroObj31 U.singular.model.dg where
  obj Q := ⟨U.singular.coh.atModule ((Source.presentation A e).entryCok Q.val.down)⟩
  map {Q T} x := literalCokerHZero31 U (Q:=Q.val) (T:=T.val) x
  map_id Q := literalCokerHZero_one31 U nz Q.val
  map_comp {Q T W} x y := literalCokerHZero_comp31 U nz (Q:=Q.val) (T:=T.val) (W:=W.val) y x

theorem originalLiteralProjectionFunctor_read31
    {Q T : Z2.Label A.normalized.potential} (x : (originalLiteralProjectionTable31 A.normalized.potential).ZMap Q T 0) :
    (originalLiteralProjectionFunctor31 U nz).map
      (show (⟨Q⟩ : Table.OriginalHZeroObj31 (originalLiteralProjectionTable31 A.normalized.potential)) ⟶ ⟨T⟩ from Table.degreeZero x) =
      U.singular.coh.fromMap (M:=(Source.presentation A e).entryCok Q.down) (N:=(Source.presentation A e).entryCok T.down)
        ((Source.presentation A e).onLiteralClosedCoker31 x) :=
  literalCokerHZero_cls31 U nz x

#print axioms originalLiteralProjectionFunctor31
#print axioms originalLiteralProjectionFunctor_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
