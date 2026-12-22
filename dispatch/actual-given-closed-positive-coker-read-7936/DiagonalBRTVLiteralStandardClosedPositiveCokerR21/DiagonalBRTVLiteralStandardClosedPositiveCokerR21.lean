import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCycle21
import HigherReconstruction.DiagonalBRTVLiteralConeMarkedCokerProj31

/-! The positive degree-zero native Test projection of the
given original closed arrow has the exact original Coker value over
the given R. Use the same standard cone, signed suspension Coker
and sign-removal map. No Frobenius triangle is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStandardClosedPositiveCokerTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStandardClosedPositiveCokerTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedPositive_onCokerR21
    (a : (ℒ).ZMap Q T 0) (z : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M) :
    s.literalSuspendCokerR31 Q.down
      (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a) z) =
        literalConeCokerProjR31 s Q.down T.down
          (literalClosedMatrix_mem21 φ₀ a) (literalClosedMatrix_comm21 φ₀ a) z :=
  literalConeShiftProj_onCoker31 s Q.down T.down
    (literalClosedMatrix_mem21 φ₀ a) (literalClosedMatrix_comm21 φ₀ a) z

#print axioms literalStandardClosedPositive_onCokerR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
