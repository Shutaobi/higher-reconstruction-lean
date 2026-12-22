import HigherReconstruction.DiagonalBRTVFiniteMFFramePartCoordinates31

/-! Read the other parity differential in the exact same finite frame
as framePart_d₁31. No change of frame or nonzero Cartier argument. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF
universe v
set_option maxRecDepth 4600
variable {A : Type v} [CommRing A] {F : A} {Q : FiniteMF A F}
variable {B C : Type} [Fintype B] [Fintype C]
variable (b : Module.Basis B A Q.E) (c : Module.Basis C A Q.O)

theorem framePart_d₀31 (z : (Q.framed b c).size.part A 0) :
    frameOddPartEquiv31 b c ((Q.framed b c).d₀ z) = Q.d₀ (frameEvenPartEquiv31 b c z) := by
  classical
  apply c.equivFun.injective
  simp only [frameOddPartEquiv31,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change (Q.blocks b c).mulVec z.val ∘ Sum.inr = c.equivFun (Q.d₀ (frameEvenPartEquiv31 b c z))
  rw [blocks,Matrix.fromBlocks_mulVec]
  change (LinearMap.toMatrix b c Q.d₀).mulVec (z.val ∘ Sum.inl) +
    (0 : Matrix C C A).mulVec (z.val ∘ Sum.inr) =
      c.equivFun (Q.d₀ (frameEvenPartEquiv31 b c z))
  rw [Matrix.zero_mulVec,add_zero]
  rw [show z.val ∘ Sum.inl = b.equivFun (frameEvenPartEquiv31 b c z) from
    (b.equivFun.apply_symm_apply (frameEvenCoordinates31 b c z)).symm]
  exact LinearMap.toMatrix_mulVec_repr b c Q.d₀ _

#print axioms framePart_d₀31
end HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF
end
