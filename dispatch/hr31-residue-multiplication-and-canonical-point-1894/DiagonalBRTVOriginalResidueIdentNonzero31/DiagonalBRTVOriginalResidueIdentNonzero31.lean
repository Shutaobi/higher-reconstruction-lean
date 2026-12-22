import HigherReconstruction.DiagonalBRTVPresentation
import HigherReconstruction.DiagonalBRTVRouteIdentZero31
import HigherReconstruction.DiagonalBRTVPointLiteralIdentNonzero31

/-!
The actual original residue label is nonzero. This uses the actual
normalized minimal closed-point factorization and the given
Orlov+PV route, exactly at its original residue mark.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}

theorem Raw.originalResidue_ident_ne_zero31 (U : Raw A e Z K) (nz : A.potential ≠ 0) :
    U.singular.model.dg.ident (U.singular.coh.atModule (Coh.residue R)) ≠ 0 := by
  intro hz
  have hm := (U.comparison.through nz).carries_ident_zero_iff31 (U.comparison.marks nz)
  have hp := point_literal_ident_ne_zero31 A.normalized.chart.hb A.normalized.chart.clean.2
  exact hp (hm.mpr hz)

#print axioms Raw.originalResidue_ident_ne_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
end
