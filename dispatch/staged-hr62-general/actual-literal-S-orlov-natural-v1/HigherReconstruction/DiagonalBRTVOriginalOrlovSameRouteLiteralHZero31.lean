import HigherReconstruction.DiagonalBRTVOriginalLiteralProjectionFunctor31
import HigherReconstruction.DiagonalBRTVOriginalOrlovSameRouteEta31

/-! The same existing BRTV/EP entry normalization promotes its
cycle-level square to all morphisms of the actual literal MF H⁰.
The chosen forward route is not recreated or presumed canonical. -/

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
local notation "ℒ" => (ordinary A.normalized.potential).model.dg
local notation "s" => Source.presentation A e

open DiagonalClasses (exacts)

def originalOrlovLiteralCokerIso31 (N : OriginalOrlovEntryNormalization31 U nz) :
    originalOrlovLiteralInverseH031 U nz ≅ originalLiteralProjectionFunctor31 U nz :=
  NatIso.ofComponents
    (fun Q => N.η Q.val)
    (fun {Q T} f => by
      obtain ⟨x,hx⟩ := (exacts ((ℒ).hom Q.val T.val) 0).mkQ_surjective f
      change Table.degreeZero x = f at hx
      change (originalOrlovLiteralInverseH031 U nz).map f ≫ (N.η T.val).hom =
        (N.η Q.val).hom ≫ (originalLiteralProjectionFunctor31 U nz).map f
      rw [← hx,originalLiteralProjectionFunctor_read31 U nz x]
      exact N.on_cycle x)

#print axioms originalOrlovLiteralCokerIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
