import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerR21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerPushoutR21

/-! The actual positive native Coker projection kills the actual
Test inclusion for the same closed first arrow. Use the original
signed block middle exactness before removing the sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStandardClosedPositiveInclTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStandardClosedPositiveInclTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedPositive_killsTestInclR21
    (a : (ℒ).ZMap Q T 0) (y : (s.entryCok T.down).M) :
    s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)
      (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = 0 := by
  let h := literalClosedMatrix_mem21 φ₀ a
  let hg := literalClosedMatrix_comm21 φ₀ a
  have hs : Factor.literalConeCokerProj31 Q.down T.down h hg
      (Factor.literalConeCokerIncl31 Q.down T.down h hg y) = 0 :=
    (Factor.literalConeCoker_middleExact31 Q.down T.down h hg _).2 ⟨y,rfl⟩
  have hz : literalConeCokerProjR31 s Q.down T.down h hg
      (literalConeCokerInclR31 s Q.down T.down h hg y) = 0 :=
    (congrArg (Factor.literalShiftCokRemoveSign31 Q.down) hs).trans
      (map_zero (Factor.literalShiftCokRemoveSign31 Q.down))
  have hi : s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i =
      literalConeCokerInclR31 s Q.down T.down h hg :=
    (literalStandardClosedCoker_legsR21 s a).2
  apply (s.literalSuspendCokerR31 Q.down).injective
  calc
    _ = literalConeCokerProjR31 s Q.down T.down h hg
          (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) :=
      literalStandardClosedPositive_onCokerR21 s a _
    _ = literalConeCokerProjR31 s Q.down T.down h hg
          (literalConeCokerInclR31 s Q.down T.down h hg y) :=
       congrArg (fun z => literalConeCokerProjR31 s Q.down T.down h hg z)
         (LinearMap.congr_fun hi y)
    _ = 0 := hz
    _ = _ := (map_zero (s.literalSuspendCokerR31 Q.down)).symm

#print axioms literalStandardClosedPositive_killsTestInclR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
