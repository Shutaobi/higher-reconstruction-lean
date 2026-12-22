import HigherReconstruction.DiagonalBRTVKernel
import HigherReconstruction.DiagonalBRTVAffine
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
universe u v w a d
variable {k : Type u} [Field k] {I : Type v} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] {R : Type a} [CommRing R] [Algebra k R] {F : P k I}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
namespace BRTV


namespace Fibre
variable {I' : Type d} {G : P k I'} (s : Fibre k R F) (t : Fibre k R G)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (g : G ∈ IsLocalRing.maximalIdeal (P k I')^2)

omit [Fintype I] [DecidableEq I] in
/-- A coordinate change over k leaves the augmentation itself unchanged. -/
theorem same_residue : s.residue h = t.residue g := by
  letI := s.locality h
  ext r
  have e : r - algebraMap k R (s.residue h r) ∈ IsLocalRing.maximalIdeal R := by
    rw [← s.residue_kernel h,RingHom.mem_ker,map_sub,AlgHom.commutes]
    exact sub_self _
  rw [← t.residue_kernel g,RingHom.mem_ker,map_sub,AlgHom.commutes,sub_eq_zero] at e
  exact e.symm

end Fibre

namespace Source
variable [CharZero k] (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)

/-- Compose the *given* algebra isomorphism with the verified formal
straightening of the residual potential. -/
def adjusted : R ≃ₐ[k] Hyp A.normalized.potential :=
  e.trans A.hyp.some

def raw : Fibre k R A.potential := Fibre.ofEquiv e
def presentation : Fibre k R A.normalized.potential := Fibre.ofEquiv (adjusted A e)

theorem specified (x : P k I) :
    A.hyp.some (e ((presentation A e).π x)) =
      Ideal.Quotient.mk (Ideal.span {A.normalized.potential}) x :=
  Fibre.commute (adjusted A e) x

theorem regular_fibre (nz : A.potential ≠ 0) : Affine A.normalized.potential :=
  affine (A.preserves_nonzero nz)

theorem augmentation :
    (presentation A e).residue A.normalized.chart.h =
      (raw A e).residue (Polar.order A.order) :=
  Fibre.same_residue _ _ _ _

theorem residue_coordinate (x : P k I) :
    (raw A e).residue (Polar.order A.order) ((presentation A e).π x) =
      constantCoeff x := by
  rw [← augmentation A e]
  exact (presentation A e).residue_eval _ _

#print axioms adjusted
#print axioms specified
#print axioms regular_fibre
#print axioms augmentation
#print axioms residue_coordinate
end Source

end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
