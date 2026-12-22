import HigherReconstruction.DiagonalBRTVLiteralConeMarkedCokerInclusionR31

/-! Read the unchanged degree-zero native Test inclusion on its
exact original R-Coker representative. Replacing the two known
R square legs by those same original closed Test arrows gives
the native first-two-arrow square, before any positive connecting
projection or stable-category passage. -/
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

theorem literalConeInclusionCoker_mkR31 (x : T.size.part (P k I) 0) :
    s.onLiteralClosedCoker31 (literalConeInclusion31 (algebraMap k (P k I)) Q T h hg)
      ((LinearMap.range T.d₁).mkQ x) =
    ((LinearMap.range (C₀).d₁).mkQ ((Factor.literalConePartsEquiv31 Q T 0 (-1) (by decide)).symm (x,0)) :
      (s.entryCok (C₀)).M) := by
  let a : (s.entryCok T).M := (LinearMap.range T.d₁).mkQ x
  calc
    _ = literalConeCokerInclR31 s Q T h hg a :=
      congrArg (fun z : (s.entryCok T).M →ₗ[R] (s.entryCok (C₀)).M => z a)
        (literalConeIncl_onCokerR31 s Q T h hg)
    _ = _ := Factor.literalConeCokerIncl_mk31 Q T h hg x

theorem literalConeNativeFirstTwoCoker_pushSquareR31 (x : (s.entryCok Q).M) :
    literalConeCokerBottomR31 s Q T h hg (literalShiftInclR31 s Q x) =
    s.onLiteralClosedCoker31 (literalConeInclusion31 (algebraMap k (P k I)) Q T h hg)
      (s.onLiteralClosedCoker31 (literalConeInput31 (algebraMap k (P k I)) Q T h hg) x) := by
  rw [literalConeIncl_onCokerR31,literalConeInput_onCokerR31]
  exact literalConeCokerPushSquareR31 s Q T h hg x

#print axioms literalConeInclusionCoker_mkR31
#print axioms literalConeNativeFirstTwoCoker_pushSquareR31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
