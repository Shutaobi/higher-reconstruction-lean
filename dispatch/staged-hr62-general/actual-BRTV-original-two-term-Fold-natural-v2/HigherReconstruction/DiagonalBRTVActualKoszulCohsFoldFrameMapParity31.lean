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
  change (foldFrameMapBasis31 B 0).equivFun ((foldFrameMapBasis31 B 0).equivFun.symm
      (Z2.FiniteMF.frameEvenCoordinates31 (Q:=foldFrameMapMF31 B)
        (foldFrameMapBasis31 B 0) (foldFrameMapBasis31 B 1)
        (Z2.literalZeroBlock31 (algebraMap k (P k I))
          (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) f).val 0 x))) =
    (foldFrameMapBasis31 B 0).equivFun (foldParityRangeMap31 f 0 (actualCohsFoldFrameEvenEquiv31 A x))
  refine ((foldFrameMapBasis31 B 0).equivFun.apply_symm_apply _).trans ?_
  change (Z2.raw (algebraMap k (P k I)) (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) f).val).mulVec
      x.val ∘ Sum.inl =
    (foldFrameMapBasis31 B 0).equivFun (foldParityRangeMap31 f 0 (actualCohsFoldFrameEvenEquiv31 A x))
  rw [actualCohsFoldLiteralStrictCycle_raw31,foldFramedRaw_even31 _ _ _ (by decide)]
  funext i
  rw [Function.comp_apply,Matrix.fromBlocks_mulVec,Sum.elim_inl,
    Matrix.zero_mulVec,add_zero]
  have hx : x.val ∘ Sum.inl =
      (foldFrameMapBasis31 A 0).equivFun (actualCohsFoldFrameEvenEquiv31 A x) :=
    ((foldFrameMapBasis31 A 0).equivFun.apply_symm_apply
      (Z2.FiniteMF.frameEvenCoordinates31 (Q:=foldFrameMapMF31 A)
        (foldFrameMapBasis31 A 0) (foldFrameMapBasis31 A 1) x)).symm
  rw [hx]
  unfold foldFramedBlock31
  rw [foldParityRangeHom_strictZero31]
  exact congrFun (LinearMap.toMatrix_mulVec_repr (foldFrameMapBasis31 A 0) (foldFrameMapBasis31 B 0)
    (foldParityRangeMap31 f 0) (actualCohsFoldFrameEvenEquiv31 A x)) i

theorem actualCohsFoldFrame_mapOdd31 (x : (actualCohsFoldLabel31 A).down.size.part (P k I) (-1)) :
    actualCohsFoldFrameOddEquiv31 B (Z2.literalZeroBlock31 (algebraMap k (P k I))
      (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) f).val (-1) x) =
        foldParityRangeMap31 f 1 (actualCohsFoldFrameOddEquiv31 A x) := by
  classical
  apply (foldFrameMapBasis31 B 1).equivFun.injective
  change (foldFrameMapBasis31 B 1).equivFun ((foldFrameMapBasis31 B 1).equivFun.symm
      (Z2.FiniteMF.frameOddCoordinates31 (Q:=foldFrameMapMF31 B)
        (foldFrameMapBasis31 B 0) (foldFrameMapBasis31 B 1)
        (Z2.literalZeroBlock31 (algebraMap k (P k I))
          (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) f).val (-1) x))) =
    (foldFrameMapBasis31 B 1).equivFun (foldParityRangeMap31 f 1 (actualCohsFoldFrameOddEquiv31 A x))
  refine ((foldFrameMapBasis31 B 1).equivFun.apply_symm_apply _).trans ?_
  change (Z2.raw (algebraMap k (P k I)) (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) f).val).mulVec
      x.val ∘ Sum.inr =
    (foldFrameMapBasis31 B 1).equivFun (foldParityRangeMap31 f 1 (actualCohsFoldFrameOddEquiv31 A x))
  rw [actualCohsFoldLiteralStrictCycle_raw31,foldFramedRaw_even31 _ _ _ (by decide)]
  funext i
  rw [Function.comp_apply,Matrix.fromBlocks_mulVec,Sum.elim_inr,
    Matrix.zero_mulVec,zero_add]
  have hx : x.val ∘ Sum.inr =
      (foldFrameMapBasis31 A 1).equivFun (actualCohsFoldFrameOddEquiv31 A x) :=
    ((foldFrameMapBasis31 A 1).equivFun.apply_symm_apply
      (Z2.FiniteMF.frameOddCoordinates31 (Q:=foldFrameMapMF31 A)
        (foldFrameMapBasis31 A 0) (foldFrameMapBasis31 A 1) x)).symm
  rw [hx]
  unfold foldFramedBlock31
  rw [foldParityRangeHom_strictZero31]
  exact congrFun (LinearMap.toMatrix_mulVec_repr (foldFrameMapBasis31 A 1) (foldFrameMapBasis31 B 1)
    (foldParityRangeMap31 f 1) (actualCohsFoldFrameOddEquiv31 A x)) i

#print axioms actualCohsFoldFrame_mapEven31
#print axioms actualCohsFoldFrame_mapOdd31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
