import HigherReconstruction.DiagonalBRTVFreeHull
import HigherReconstruction.DiagonalBRTVRaw
import HigherReconstruction.DiagonalBRTVTransferClosed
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

namespace Singularity
variable (S : Singularity k R)

abbrev residue := S.coh.atModule (Coh.residue R)
abbrev supported := S.model.hull S.residue

/-- Minimal dg-level comparison data for the chosen singularity
presentation. The structural map P→R is fixed, as are the parity
matrix category and its odd-block cokernel normalization. Neither
a presentation of another singularity category nor a triangulation
on this one is provided as input. -/
structure Comparison [CharZero k] (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)
    (S : Singularity k R) where
  orlov : Orlov (Source.presentation A e) S (ordinary A.normalized.potential)
  coker : orlov.Entry
  pv : Koszul (Source.presentation A e) S

namespace Comparison
variable [CharZero k] {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
    {S : Singularity k R} (u : Comparison A e S) (nz : A.potential ≠ 0)

/-- Compose the actual matrix realization with BRTV, inverting
its specified equivalence, then use the given H⁰ identification
of the stabilized point. -/
def through (u : Comparison A e S) (nz : A.potential ≠ 0) :
    Route (free A.normalized.potential) S.model :=
  ((ordinary A.normalized.potential).raw (Source.splitClosed A)).trans
    ((u.orlov.forward (Source.regular_fibre A nz)).symm.trans (Route.identityLeg S.model))

theorem marks : (u.through nz).carries (point A.normalized.chart.hb) S.residue := by
  exact ⟨_,(ordinary A.normalized.potential).raw_at (Source.splitClosed A) _,
    _,u.orlov.by_entry u.coker (Source.regular_fibre A nz) _,
    Route.identifies (u.pv (parameters k I) (A.preserves_nonzero nz)
      A.normalized.chart.h _ A.normalized.chart.hb)⟩

include u nz

theorem complete : Table.Karoubi.closed S.model.dg :=
  (u.through nz).karoubi.mp (Source.splitClosed A)

theorem idempotent : Table.Karoubi.closed S.supported.dg :=
  Table.Hull.closed (u.complete nz) _

theorem restrict :
    Nonempty (Route A.normalized.chart.geometry S.supported) :=
  Slice.intrinsic (u.through nz) (u.marks nz)

#print axioms through
#print axioms marks
#print axioms complete
#print axioms idempotent
#print axioms restrict
end Comparison
end Singularity
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
