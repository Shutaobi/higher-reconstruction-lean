import HigherReconstruction.DiagonalBRTVLiteralConeShiftProjCoordinates31
import HigherReconstruction.DiagonalBRTVLiteralStandardConeCoker31
import HigherReconstruction.DiagonalBRTVLiteralShiftCokSign31
import HigherReconstruction.DiagonalBRTVLiteralSuspendCokerR31

/-! The ordinary Coker of the actual shifted connecting cycle
is the actual geometric cone projection, using the same original
odd quotient after removing its presentation sign. -/
noncomputable section
universe u v
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
variable {A : Type v} [CommRing A] {f : A} (Q T : Factor A f)
variable {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
local notation "C₀" => (literalConeFactor31 Q T g h hg)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalConeCokerProjPositive31 : (C₀).cok →ₗ[A] literalShiftCok31 Q :=
  (literalShiftCokRemoveSign31 Q).comp (literalConeCokerProj31 Q T h hg)

theorem literalConeCokerProjPositive_mk31 (x : (C₀).size.part A 0) :
    literalConeCokerProjPositive31 Q T h hg ((LinearMap.range (C₀).d₁).mkQ x) =
      (LinearMap.range Q.d₀).mkQ (literalConePartsEquiv31 Q T 0 (-1) (by decide) x).2 := by
  change literalShiftCokRemoveSign31 Q (literalConeCokerProj31 Q T h hg
    ((LinearMap.range (C₀).d₁).mkQ x)) = _
  rw [literalConeCokerProj_mk31,literalShiftCokRemoveSign_mk31]

variable {k : Type u} [Field k] (φ : k →+* A)

theorem literalConeShiftProj_closedToCoker31 (x : (C₀).cok) :
    literalSuspendCoker31 Q (literalClosedToCoker31 φ (literalConeShiftProj31 φ Q T h hg) x) =
      literalConeCokerProjPositive31 Q T h hg x := by
  obtain ⟨z,rfl⟩ := (LinearMap.range (C₀).d₁).mkQ_surjective x
  rw [literalClosedToCoker_mk31,literalSuspendCoker_mk31,literalConeCokerProjPositive_mk31,
    literalConeShiftProj_zeroBlock31]

#print axioms literalConeCokerProjPositive_mk31
#print axioms literalConeShiftProj_closedToCoker31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q T : Z2.Factor (P k I) F)
variable {g : Matrix T.size.idx Q.size.idx (P k I)}
  (h : g ∈ Q.size.entries T.size (P k I) 0) (hg : T.D*g=g*Q.D)
local notation "C₀" => Factor.literalConeFactor31 Q T g h hg

def literalConeCokerProjR31 : (s.entryCok (C₀)).M →ₗ[R] (s.literalShiftCokCoh31 Q).M :=
  s.descendMap (C₀).killed (Factor.literalShiftCok_killed31 Q) (Factor.literalConeCokerProjPositive31 Q T h hg)

theorem literalConeShiftProj_onCoker31 (x : (s.entryCok (C₀)).M) :
    literalSuspendCokerR31 s Q
      (s.onLiteralClosedCoker31 (literalConeShiftProj31 (algebraMap k (P k I)) Q T h hg) x) =
        literalConeCokerProjR31 s Q T h hg x :=
  Factor.literalConeShiftProj_closedToCoker31 Q T h hg (algebraMap k (P k I)) x

#print axioms literalConeCokerProjR31
#print axioms literalConeShiftProj_onCoker31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
