import HigherReconstruction.DiagonalBRTVMarked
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
variable [CharZero k] (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)
    (nz : A.potential ≠ 0)

/-- The dependencies for one *specified* original equation and the
specified algebra isomorphism. No field is a route on either supported
subcategory. The matrix-to-Karoubi step and the triangle dictionary are
not part of the assertion of BRTV Theorem 2.49. -/
structure Inputs (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)
    (nz : A.potential ≠ 0) (Z : Cat.DG k L) (K : O) where
  singular : Singularity k R
  matrices : Matrices A.normalized.potential
  original : Presentation singular Z K
  orlov : Orlov (presentation A e) singular matrices
  coker : orlov.Coker
  pv : Koszul (presentation A e) singular
  split : Table.Karoubi.closed (free A.normalized.potential).dg
  triangles : Slice.ExactTriangles (orlov.route original split (regular_fibre A nz))

variable {A e nz}

theorem Inputs.supported (U : Inputs A e nz Z K) :
    Nonempty (Route A.normalized.chart.geometry (Z.full (L.thickOf K)).world.enhancement) :=
  U.orlov.supported U.original U.split (A.preserves_nonzero nz)
    A.normalized.chart.h A.normalized.chart.hb U.coker U.pv U.triangles

/-- The same augmentation was used before and after straightening.
This is at the level of the actual zero-coordinate coefficient in
PV's cokernel map, not just a count of dimensions of residue fields. -/
theorem original_residue (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)
    (x : (point A.normalized.chart.hb).obj.part 0) :
    (raw A e).residueIso (Polar.order A.order)
      ((presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb
        ((LinearMap.range (Fold.d₁ (point A.normalized.chart.hb))).mkQ x)) =
      constantCoeff ((KoszulExteriorCone.aug x.val) 0) := by
  rw [Fibre.comparison_mk]
  exact ((raw A e).residueIso_mk (Polar.order A.order) _).trans (residue_coordinate A e _)

#print axioms Inputs.supported
#print axioms original_residue
#check Inputs.supported
end Source
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
