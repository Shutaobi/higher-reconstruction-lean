import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31
import HigherReconstruction.DiagonalBRTVOriginalLiteralProjectionFunctor31

/-! The three literal-label declarations from the original same-route
module, with the very same chosen U.orlov inverse and the original
cokernel-on-cycle law. The older free-Probe Fold construction is a
consumer, not an input to the literal normalization interface. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
open DiagonalClasses (exacts)
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)

set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev originalOrlovLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (ordinary F).model.dg

/-- The actual inverse of the actual Orlov route for this presentation. -/
def originalOrlovLiteralInverseH031 :
    Table.OriginalHZeroObj31 (originalOrlovLiteralTable31 A.normalized.potential) ⥤ Table.OriginalHZeroObj31 U.singular.model.dg :=
  ((U.orlov.forward (Source.regular_fibre A nz)).originalHZeroEquiv31).inverse

abbrev originalOrlovEntryCohObj31 (Q : Z2.Label A.normalized.potential) :
    Table.OriginalHZeroObj31 U.singular.model.dg :=
  ⟨U.singular.coh.atModule ((Source.presentation A e).entryCok Q.down)⟩

/-- BRTV Theorem 2.49 proof, with the cokernel inverse on morphisms
as in EP Theorem 2.7, expressed for the exact current U.
`U.coker` gives endpoint matching only; it does not synthesize this. -/
structure OriginalOrlovEntryNormalization31 where
  η (Q : Z2.Label A.normalized.potential) :
      (originalOrlovLiteralInverseH031 U nz).obj ⟨Q⟩ ≅ originalOrlovEntryCohObj31 U Q
  on_cycle {Q T : Z2.Label A.normalized.potential} (x : (originalOrlovLiteralTable31 A.normalized.potential).ZMap Q T 0) :
    (originalOrlovLiteralInverseH031 U nz).map
      (show (⟨Q⟩ : Table.OriginalHZeroObj31 (originalOrlovLiteralTable31 A.normalized.potential)) ⟶ ⟨T⟩ from Table.degreeZero x) ≫ (η T).hom =
      (η Q).hom ≫ U.singular.coh.fromMap (M:=(Source.presentation A e).entryCok Q.down) (N:=(Source.presentation A e).entryCok T.down)
        ((Source.presentation A e).onLiteralClosedCoker31 x)

#print axioms originalOrlovLiteralInverseH031
#print axioms originalOrlovEntryCohObj31
#print axioms OriginalOrlovEntryNormalization31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
