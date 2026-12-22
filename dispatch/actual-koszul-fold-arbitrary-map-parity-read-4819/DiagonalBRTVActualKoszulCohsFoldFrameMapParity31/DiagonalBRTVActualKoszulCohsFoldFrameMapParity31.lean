import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralHZero31
import HigherReconstruction.DiagonalBRTVFiniteMFFramePartCoordinates31
import HigherReconstruction.DiagonalBRTVLiteralOrlovTwoTerm31

/-! The literal closed Fold of a strict arrow, evaluated in the
same chosen Fold bases, is the actual map on both parity ranges. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
set_option maxRecDepth 4300

private abbrev foldFrameMapMF31 (A : actualKoszulFiniteProjectiveObj31 F) :=
  foldTotalFiniteMF31 A.val A.property
private abbrev foldFrameMapBasis31 (A : actualKoszulFiniteProjectiveObj31 F) (p : ℤ) :=
  foldFramedBasis31 A.val A.property p

def actualCohsFoldFrameEvenEquiv31 (A : actualKoszulFiniteProjectiveObj31 F) :
    (actualCohsFoldLabel31 A).down.size.part (P k I) 0 ≃ₗ[P k I] foldParityRange31 A.val 0 :=
  Z2.FiniteMF.frameEvenPartEquiv31 (Q:=foldFrameMapMF31 A) (foldFrameMapBasis31 A 0) (foldFrameMapBasis31 A 1)

def actualCohsFoldFrameOddEquiv31 (A : actualKoszulFiniteProjectiveObj31 F) :
    (actualCohsFoldLabel31 A).down.size.part (P k I) (-1) ≃ₗ[P k I] foldParityRange31 A.val 1 :=
  Z2.FiniteMF.frameOddPartEquiv31 (Q:=foldFrameMapMF31 A) (foldFrameMapBasis31 A 0) (foldFrameMapBasis31 A 1)

variable {A B : actualKoszulFiniteProjectiveObj31 F}
variable (f : A.val ⟶ B.val)

theorem actualCohsFoldFrame_mapEven31 (x : (actualCohsFoldLabel31 A).down.size.part (P k I) 0) :
    actualCohsFoldFrameEvenEquiv31 B (Z2.literalZeroBlock31 (algebraMap k (P k I))
      (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) f).val 0 x) =
        foldParityRangeMap31 f 0 (actualCohsFoldFrameEvenEquiv31 A x) := by
  classical
  apply (foldFrameMapBasis31 B 0).equivFun.injective
  simp only [actualCohsFoldFrameEvenEquiv31,Z2.FiniteMF.frameEvenPartEquiv31,
    LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change (Z2.raw (algebraMap k (P k I)) (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) f).val).mulVec
      x.val ∘ Sum.inl =
    (foldFrameMapBasis31 B 0).equivFun (foldParityRangeMap31 f 0 (actualCohsFoldFrameEvenEquiv31 A x))
  rw [actualCohsFoldLiteralStrictCycle_raw31,foldFramedRaw_even31 _ _ _ (by decide),Matrix.fromBlocks_mulVec]
  change (foldFramedBlock31 A.property B.property
    (ofChain (A:=A.val.base) (B:=B.val.base) f.val).val 0 0 (by decide)).mulVec (x.val ∘ Sum.inl) +
      (0 : Matrix (foldFramedIndex31 B.val 0) (foldFramedIndex31 A.val 1) (P k I)).mulVec
        (x.val ∘ Sum.inr) = _
  rw [Matrix.zero_mulVec,add_zero]
  have hx : x.val ∘ Sum.inl =
      (foldFrameMapBasis31 A 0).equivFun (actualCohsFoldFrameEvenEquiv31 A x) :=
    ((foldFrameMapBasis31 A 0).equivFun.apply_symm_apply
      (Z2.FiniteMF.frameEvenCoordinates31 (Q:=foldFrameMapMF31 A)
        (foldFrameMapBasis31 A 0) (foldFrameMapBasis31 A 1) x)).symm
  rw [hx]
  unfold foldFramedBlock31
  rw [foldParityRangeHom_strictZero31]
  exact LinearMap.toMatrix_mulVec_repr (foldFrameMapBasis31 A 0) (foldFrameMapBasis31 B 0) _ _

theorem actualCohsFoldFrame_mapOdd31 (x : (actualCohsFoldLabel31 A).down.size.part (P k I) (-1)) :
    actualCohsFoldFrameOddEquiv31 B (Z2.literalZeroBlock31 (algebraMap k (P k I))
      (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) f).val (-1) x) =
        foldParityRangeMap31 f 1 (actualCohsFoldFrameOddEquiv31 A x) := by
  classical
  apply (foldFrameMapBasis31 B 1).equivFun.injective
  simp only [actualCohsFoldFrameOddEquiv31,Z2.FiniteMF.frameOddPartEquiv31,
    LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change (Z2.raw (algebraMap k (P k I)) (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) f).val).mulVec
      x.val ∘ Sum.inr =
    (foldFrameMapBasis31 B 1).equivFun (foldParityRangeMap31 f 1 (actualCohsFoldFrameOddEquiv31 A x))
  rw [actualCohsFoldLiteralStrictCycle_raw31,foldFramedRaw_even31 _ _ _ (by decide),Matrix.fromBlocks_mulVec]
  change (0 : Matrix (foldFramedIndex31 B.val 1) (foldFramedIndex31 A.val 0) (P k I)).mulVec
      (x.val ∘ Sum.inl) +
    (foldFramedBlock31 A.property B.property
      (ofChain (A:=A.val.base) (B:=B.val.base) f.val).val 1 1 (by decide)).mulVec (x.val ∘ Sum.inr) = _
  rw [Matrix.zero_mulVec,zero_add]
  have hx : x.val ∘ Sum.inr =
      (foldFrameMapBasis31 A 1).equivFun (actualCohsFoldFrameOddEquiv31 A x) :=
    ((foldFrameMapBasis31 A 1).equivFun.apply_symm_apply
      (Z2.FiniteMF.frameOddCoordinates31 (Q:=foldFrameMapMF31 A)
        (foldFrameMapBasis31 A 0) (foldFrameMapBasis31 A 1) x)).symm
  rw [hx]
  unfold foldFramedBlock31
  rw [foldParityRangeHom_strictZero31]
  exact LinearMap.toMatrix_mulVec_repr (foldFrameMapBasis31 A 1) (foldFrameMapBasis31 B 1) _ _

#print axioms actualCohsFoldFrame_mapEven31
#print axioms actualCohsFoldFrame_mapOdd31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
