import HigherReconstruction.DiagonalBRTVLiteralClosedFromBlocks31
import HigherReconstruction.DiagonalBRTVLiteralCokerLiftBlocks31

/-! Fullness on ordinary morphisms between the actual two literal
cokernels over the original fixed fibre, before taking the stable
quotient. This assertion supplies an actual closed matrix. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem originalLiteralCoker_lift31 (hnz : Function.Injective (fun p : P k I => F*p))
    (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    ∃ x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0,
      s.onLiteralClosedCoker31 x = g := by
  obtain ⟨e,o,he,h₁,h₀⟩ := originalCokerMap_lift_blocks31 s hnz g
  let x := Z2.literalClosedFromBlocks31 e o h₁ h₀ (algebraMap k (P k I))
  refine ⟨x,LinearMap.ext ?_⟩
  intro w
  obtain ⟨z,rfl⟩ := (LinearMap.range Q.down.d₁).mkQ_surjective w
  rw [onLiteralClosedCoker_mk31]
  exact (congrArg (fun v => (LinearMap.range T.down.d₁).mkQ v)
    (Z2.literalClosedFromBlocks_even31 e o h₁ h₀ (algebraMap k (P k I)) z)).trans (he z)

#print axioms originalLiteralCoker_lift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
