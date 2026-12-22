import HigherReconstruction.DiagonalBRTVOrdinary
import HigherReconstruction.DiagonalBRTVMatrixReal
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


namespace Projection
variable {C : Category.{u,u,u+1} k} (S : Projection R C) {X Y : Coh R}

theorem matching (a : X.M ≃ₗ[R] Y.M) :
    Nonempty (C.dg.Match (S.atModule X) (S.atModule Y)) := by
  have h : C.dg.Invertible (S.fromMap (M:=X) (N:=Y) a.toLinearMap) := by
    refine ⟨S.fromMap (M:=Y) (N:=X) a.symm.toLinearMap,?_,?_⟩
    · rw [← S.mul,show a.symm.toLinearMap.comp a.toLinearMap = LinearMap.id from
        LinearMap.ext a.symm_apply_apply,S.one]
    · rw [← S.mul,show a.toLinearMap.comp a.symm.toLinearMap = LinearMap.id from
        LinearMap.ext a.apply_symm_apply,S.one]
  exact h.matching
end Projection

namespace Fibre
omit [Fintype I] [DecidableEq I]
variable (s : Fibre k R F)

/-- Cokernel of the actual odd→even matrix block made a module over
the specified quotient ring, not via an abstract isomorphic copy. -/
def entryCok (s : Fibre k R F) (Q : Z2.Factor (P k I) F) : Coh R where
  M := Q.cok
  mod := s.descend Q.killed
  finite := by
    letI := Q.cok_finite
    exact s.finite_descend Q.killed

def isoCok (V : Probe (P k I) (curvature F)) :
    (s.cokernel V).M ≃ₗ[R] (s.entryCok (Z2.fold V)).M :=
  LinearEquiv.ofBijective (s.descendMap (Fold.killed V) (Z2.fold V).killed
    (Z2.equivalentCok V).toLinearMap) (Z2.equivalentCok V).bijective

#print axioms Projection.matching
#print axioms entryCok
#print axioms isoCok
end Fibre
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
