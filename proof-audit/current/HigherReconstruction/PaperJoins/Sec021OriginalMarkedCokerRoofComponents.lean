import HigherReconstruction.DiagonalBRTVLiteralConeRPushout31
import HigherReconstruction.DiagonalBRTVLiteralConeMarkedCokerInclusionR31
import HigherReconstruction.DiagonalBRTVLiteralConeProjectionOnFreeShiftR31
import Mathlib.LinearAlgebra.Prod

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q T : Z2.Factor (P k I) F)
variable {g : Matrix T.size.idx Q.size.idx (P k I)}
variable (h : g ∈ Q.size.entries T.size (P k I) 0) (hg : T.D * g = g * Q.D)

set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

/-- On the given matrix representative let L be the displayed two-term complex with
differential (a,-j). Its maps to the two cones have degree -1 components id and
-id respectively; ε is the augmentation to the original pushout in degree zero. -/
theorem originalConeRoof_components21 :
    let a := s.onLiteralClosedCoker31 (literalConeInput31 (algebraMap k (P k I)) Q T h hg)
    let j := literalShiftInclR31 s Q
    let b := literalConeCokerInclR31 s Q T h hg
    let v := literalConeCokerBottomR31 s Q T h hg
    let d := LinearMap.prod a (-j)
    let ε := LinearMap.coprod b v
    let p₁ := LinearMap.fst R (s.entryCok T).M (s.literalShiftFreeCoh31 Q).M
    let p₂ := LinearMap.snd R (s.entryCok T).M (s.literalShiftFreeCoh31 Q).M
    let negA := -(LinearMap.id : (s.entryCok Q).M →ₗ[R] (s.entryCok Q).M)
    p₁.comp d = a ∧ p₂.comp d = j.comp negA ∧ ε.comp d = 0 ∧
      ε.comp (LinearMap.inl R (s.entryCok T).M (s.literalShiftFreeCoh31 Q).M) = b ∧
      ε.comp (LinearMap.inr R (s.entryCok T).M (s.literalShiftFreeCoh31 Q).M) = v ∧
      (literalConeCokerProjR31 s Q T h hg).comp v = literalShiftProjR31 s Q := by
  let a := s.onLiteralClosedCoker31 (literalConeInput31 (algebraMap k (P k I)) Q T h hg)
  let j := literalShiftInclR31 s Q
  let b := literalConeCokerInclR31 s Q T h hg
  let v := literalConeCokerBottomR31 s Q T h hg
  have ba (x : (s.entryCok Q).M) : b (a x) = v (j x) := by
    change literalConeCokerInclR31 s Q T h hg
      (s.onLiteralClosedCoker31 (literalConeInput31 (algebraMap k (P k I)) Q T h hg) x) = _
    rw [literalConeInput_onCokerR31 s Q T h hg]
    exact (literalConeCokerPushSquareR31 s Q T h hg x).symm
  refine ⟨LinearMap.fst_prod a (-j), ?_, ?_, LinearMap.coprod_inl b v,
    LinearMap.coprod_inr b v, ?_⟩
  · apply LinearMap.ext
    intro x
    change -(j x) = j (-x)
    exact (map_neg j x).symm
  · apply LinearMap.ext
    intro x
    change b (a x) + v (-(j x)) = 0
    rw [map_neg, ba x, add_neg_cancel]
  · apply LinearMap.ext
    intro y
    exact literalConeCokerProjR_onOriginalFreeShift31 s Q T h hg y

#print axioms originalConeRoof_components21

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
