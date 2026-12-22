import HigherReconstruction.DiagonalBRTVCoh
import HigherReconstruction.DiagonalBRTVAugmentation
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


namespace Fibre
open KoszulExteriorCone
variable [IsLocalRing R] (s : Fibre k R F)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    {b : I → P k I} (hb : Splits F b)
omit [DecidableEq I]

/-- PV's map (2.19) for the actual unfolded stabilization, over the
user-specified quotient R, landing in R/m_R. -/
def comparison (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (hb : Splits F b) :
    (s.cokernel (point hb)).M →ₗ[R] (Coh.residue R).M where
  toFun z := s.residueMap h (PV.augment hb z)
  map_add' x y := by
    change s.residueMap h (PV.augment hb (x+y)) = _
    rw [map_add,map_add]
  map_smul' r x := by
    obtain ⟨q,rfl⟩ := s.onto r
    change s.residueMap h (PV.augment hb (s.act (s.π q) x)) =
      s.π q • (s.residueMap h (PV.augment hb x))
    rw [s.act_eq (Fold.killed (point hb)),map_smul,Algebra.smul_def,Algebra.smul_def,map_mul]
    rfl

theorem comparison_mk (x : (point hb).obj.part 0) :
    s.comparison h hb ((LinearMap.range (Fold.d₁ (point hb))).mkQ x) =
    (show (Coh.residue R).M from
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (s.π ((aug x.val) 0))) := rfl

theorem comparison_onto : Function.Surjective (s.comparison h hb) :=
  (s.residueMap_bij h).surjective.comp (PV.onto hb)

theorem closed_point (x : (point hb).obj.part 0) :
    s.residueIso h (s.comparison h hb ((LinearMap.range (Fold.d₁ (point hb))).mkQ x)) =
      constantCoeff ((aug x.val) 0) :=
  s.residueIso_coordinate h _

#print axioms comparison_mk
#print axioms comparison_onto
#print axioms closed_point
end Fibre
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
