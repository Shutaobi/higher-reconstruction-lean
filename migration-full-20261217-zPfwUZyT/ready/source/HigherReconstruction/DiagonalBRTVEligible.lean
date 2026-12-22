import HigherReconstruction.DiagonalBRTVAdmitRoute
import HigherReconstruction.DiagonalBRTVAdmitMatrix
import HigherReconstruction.DiagonalBRTVAdmitHull
import HigherReconstruction.DiagonalBRTVSingHull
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


variable [IsLocalRing R] [CharZero k]

namespace Singularity
variable (S : Singularity k R)

abbrev marked : S.supported.Obj := ⟨S.residue,Table.Hull.base⟩

omit [CharZero k] in
theorem generates (x : S.supported.Obj) : S.supported.dg.Hull S.marked x :=
  Table.Hull.generator S.residue x

namespace Comparison
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
    {S : Singularity k R} (u : Comparison A e S) (nz : A.potential ≠ 0)
include u nz

theorem all_pre : S.model.dg.Pretriangulated :=
  (u.through nz).pre.mp (Slice.pre _ _)

theorem pre : S.supported.dg.Pretriangulated :=
  Table.Hull.pre S.residue (u.all_pre nz)

theorem eligible : S.supported.dg.Pretriangulated ∧ Table.Karoubi.closed S.supported.dg :=
  ⟨u.pre nz,u.idempotent nz⟩

#print axioms generates
#print axioms all_pre
#print axioms eligible
end Comparison
end Singularity
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
