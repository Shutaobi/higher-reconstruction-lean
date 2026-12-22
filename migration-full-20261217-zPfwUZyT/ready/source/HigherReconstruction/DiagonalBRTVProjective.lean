import HigherReconstruction.DiagonalBRTVClosed
import HigherReconstruction.DiagonalBRTVChart
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v w a d
variable {k : Type u} [Field k] {I : Type u} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] {R : Type u} [CommRing R] [Algebra k R] {F : P k I}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
namespace BRTV


variable [IsLocalRing R]
    {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
    {s : Fibre k R F} {b : I → P k I}

namespace Source
variable [CharZero k] (A : Split k I J)

theorem splitClosed : Table.Karoubi.closed (free A.normalized.potential).dg :=
  Projector.closed (algebraMap k (P k I)) ((Fibre.max_iff _).mp
    (Ideal.pow_le_self (by decide : 2 ≠ 0) A.normalized.chart.h))

/-- Only the specified dg presentations and comparison results remain.
No idempotent-completeness assumption is made on finite free matrices.
The cone dictionary is relative to the exact chosen path, as Dist
is separate from the Class/Mul fields of the enhancement. -/
structure Citations (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)
    (nz : A.potential ≠ 0) (Z : Cat.DG k L) (K : O) where
  singular : Singularity k R
  matrices : Matrices A.normalized.potential
  original : Presentation singular Z K
  orlov : Orlov (presentation A e) singular matrices
  coker : orlov.Coker
  pv : Koszul (presentation A e) singular
  triangles : Slice.ExactTriangles
    (orlov.route original (splitClosed A) (regular_fibre A nz))

variable {A} {e : R ≃ₐ[k] Hyp A.potential} {nz : A.potential ≠ 0}

def Citations.inputs (U : Citations A e nz Z K) : Inputs A e nz Z K :=
  ⟨U.singular,U.matrices,U.original,U.orlov,U.coker,U.pv,splitClosed A,U.triangles⟩

theorem Citations.supported (U : Citations A e nz Z K) :
    Nonempty (Route A.normalized.chart.geometry (Z.full (L.thickOf K)).world.enhancement) :=
  U.inputs.supported

#print axioms splitClosed
#print axioms Citations.supported
end Source

end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
