import HigherReconstruction.DiagonalBRTVLiteralConeMarkedCokerInclusion31
import HigherReconstruction.DiagonalBRTVLiteralConeRPushoutMaps31

/-! The same f and Test i are the original R-linear Coker pushout
arrows, before stable quotienting and without a chosen conjugacy. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q T : Z2.Factor (P k I) F)
variable {g : Matrix T.size.idx Q.size.idx (P k I)}
  (h : g ∈ Q.size.entries T.size (P k I) 0) (hg : T.D*g=g*Q.D)
local notation "C₀" => Factor.literalConeFactor31 Q T g h hg
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalConeInput_onCokerR31 :
    s.onLiteralClosedCoker31 (literalConeInput31 (algebraMap k (P k I)) Q T h hg) =
      literalConeCokerSourceR31 s Q T h hg := by
  apply LinearMap.ext
  intro x
  exact congrArg (fun m : Q.cok →ₗ[P k I] T.cok => m x)
    (literalConeInput_closedToCoker31 (algebraMap k (P k I)) Q T h hg)

theorem literalConeIncl_onCokerR31 :
    s.onLiteralClosedCoker31 (literalConeInclusion31 (algebraMap k (P k I)) Q T h hg) =
      literalConeCokerInclR31 s Q T h hg := by
  apply LinearMap.ext
  intro x
  exact congrArg (fun m : T.cok →ₗ[P k I] (C₀).cok => m x)
    (literalConeIncl_closedToCoker31 (algebraMap k (P k I)) Q T h hg)

#print axioms literalConeInput_onCokerR31
#print axioms literalConeIncl_onCokerR31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
