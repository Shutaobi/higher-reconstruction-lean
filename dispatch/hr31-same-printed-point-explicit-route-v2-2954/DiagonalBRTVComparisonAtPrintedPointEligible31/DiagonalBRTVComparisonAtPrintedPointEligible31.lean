import HigherReconstruction.DiagonalBRTVComparisonAtPrintedPoint31
import HigherReconstruction.DiagonalBRTVEligible

/-! Eligibility uses the unchanged whole dg route, not the supplied
normalization on all Q or the PV theorem for all coordinate splits. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.ComparisonAtPrintedPoint31
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open Axis.MatrixBar.FirstJet
universe u w
variable {k : Type u} [Field k] [CharZero k] {I : Type u} {J : Type w}
  [Fintype I] [DecidableEq I] [Fintype J] {R : Type u} [CommRing R] [Algebra k R]
  [IsLocalRing R] {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
  {S : Singularity k R} {nz : A.potential ≠ 0}
  (q : ComparisonAtPrintedPoint31 A e S nz)
set_option maxHeartbeats 850000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

include q in
theorem eligible31 :
    S.supported.dg.Pretriangulated ∧ Table.Karoubi.closed S.supported.dg :=
  ⟨Table.Hull.pre S.residue (q.through31.pre.mp (Slice.pre _ _)),
    Table.Hull.closed (q.through31.karoubi.mp (Source.splitClosed A)) _⟩

#print axioms eligible31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.ComparisonAtPrintedPoint31
end
