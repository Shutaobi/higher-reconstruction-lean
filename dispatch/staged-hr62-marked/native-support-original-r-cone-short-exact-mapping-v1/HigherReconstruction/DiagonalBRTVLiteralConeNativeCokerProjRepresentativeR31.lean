import HigherReconstruction.DiagonalBRTVLiteralConeMarkedCokerProj31

/-! Read the actual native suspended projection on the original
even Coker representative after descent to the same R. Its
value is precisely the positive lower block, not a newly
selected representative of the connecting class. -/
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

theorem literalConeNativeShiftProjCoker_mkR31 (x : (C₀).size.part (P k I) 0) :
    literalSuspendCokerR31 s Q
      (s.onLiteralClosedCoker31 (literalConeShiftProj31 (algebraMap k (P k I)) Q T h hg)
        ((LinearMap.range (C₀).d₁).mkQ x)) =
    ((LinearMap.range Q.d₀).mkQ (Factor.literalConePartsEquiv31 Q T 0 (-1) (by decide) x).2 :
      (s.literalShiftCokCoh31 Q).M) := by
  let y : (s.entryCok (C₀)).M := (LinearMap.range (C₀).d₁).mkQ x
  exact (literalConeShiftProj_onCoker31 s Q T h hg y).trans
    (Factor.literalConeCokerProjPositive_mk31 Q T h hg x)

#print axioms literalConeNativeShiftProjCoker_mkR31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
