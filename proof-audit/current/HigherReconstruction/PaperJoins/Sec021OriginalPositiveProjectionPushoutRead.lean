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

/-- The positive, sign-removed ordinary projection is the unique map out of this
very pushout with legs zero and the prescribed free quotient. Its pullback along ε
is exactly the degree-zero component of the map to Cone(j) followed by that quotient. -/
theorem originalPositiveProjection_isPushoutRead21 :
    let b := literalConeCokerInclR31 s Q T h hg
    let v := literalConeCokerBottomR31 s Q T h hg
    let q := literalConeCokerProjR31 s Q T h hg
    let pr := literalShiftProjR31 s Q
    let ε := LinearMap.coprod b v
    q.comp b = 0 ∧
      q.comp ε = pr.comp (LinearMap.snd R (s.entryCok T).M (s.literalShiftFreeCoh31 Q).M) ∧
      ∀ (p : (s.entryCok (Factor.literalConeFactor31 Q T g h hg)).M →ₗ[R]
        (s.literalShiftCokCoh31 Q).M),
        (∀ y, p (b y) = 0) → (∀ y, p (v y) = pr y) → p = q := by
  let b := literalConeCokerInclR31 s Q T h hg
  let v := literalConeCokerBottomR31 s Q T h hg
  let q := literalConeCokerProjR31 s Q T h hg
  let pr := literalShiftProjR31 s Q
  have hb (y : (s.entryCok T).M) : q (b y) = 0 := by
    change Factor.literalShiftCokRemoveSign31 Q
      (Factor.literalConeCokerProj31 Q T h hg (Factor.literalConeCokerIncl31 Q T h hg y)) = 0
    have old := (Factor.literalConeCoker_middleExact31 Q T h hg
      (Factor.literalConeCokerIncl31 Q T h hg y)).mpr ⟨y, rfl⟩
    exact (congrArg (Factor.literalShiftCokRemoveSign31 Q) old).trans (map_zero _)
  have hv (y : (s.literalShiftFreeCoh31 Q).M) : q (v y) = pr y :=
    literalConeCokerProjR_onOriginalFreeShift31 s Q T h hg y
  have sq (x : (s.entryCok Q).M) :
      (0 : (s.entryCok T).M →ₗ[R] (s.literalShiftCokCoh31 Q).M)
        (literalConeCokerSourceR31 s Q T h hg x) = pr (literalShiftInclR31 s Q x) := by
    calc
      _ = q (b (literalConeCokerSourceR31 s Q T h hg x)) := (hb _).symm
      _ = q (v (literalShiftInclR31 s Q x)) :=
        congrArg q (literalConeCokerPushSquareR31 s Q T h hg x).symm
      _ = pr (literalShiftInclR31 s Q x) := hv _
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    exact hb
  · apply LinearMap.ext
    intro z
    change q (b z.1 + v z.2) = pr z.2
    rw [map_add, hb, hv, zero_add]
  · intro p hpB hpI
    obtain ⟨w, _, hw⟩ := literalConeCoker_isPushoutR31 s Q T h hg
      (0 : (s.entryCok T).M →ₗ[R] (s.literalShiftCokCoh31 Q).M) pr sq
    exact (hw p ⟨hpB, hpI⟩).trans (hw q ⟨hb, hv⟩).symm

#print axioms originalPositiveProjection_isPushoutRead21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
