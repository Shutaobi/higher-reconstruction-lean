import HigherReconstruction.DiagonalBRTVActualKoszulFoldParityEquiv31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedBlockDiff31

/-! Use exactly the two already chosen Fold bases. In their combined
coordinates, the actual total d+h is the original framed D. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
open scoped Classical
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

private def foldJoinSumCoords31 {R X Y : Type*} [CommRing R] :
    ((X → R) × (Y → R)) ≃ₗ[R] ((X ⊕ Y) → R) where
  toFun := fun a => Sum.elim a.1 a.2
  invFun := fun a => (a ∘ Sum.inl,a ∘ Sum.inr)
  map_add' := by
    intro x y
    funext j
    cases j <;> rfl
  map_smul' := by
    intro a x
    funext j
    cases j <;> rfl
  left_inv := by
    rintro ⟨x,y⟩
    rfl
  right_inv := by
    intro x
    funext j
    cases j <;> rfl

variable (A : KoszulBounded31 F)
  (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))

def foldFramedCoords31 :
    foldTotalCarrier31 A ≃ₗ[P k I] ((foldFramedFactor31 A hA).size.idx → P k I) :=
  let e : (foldParityRange31 A 0 × foldParityRange31 A 1) ≃ₗ[P k I]
      ((foldFramedIndex31 A 0 → P k I) × (foldFramedIndex31 A 1 → P k I)) :=
    LinearEquiv.prodCongr (foldFramedBasis31 A hA 0).equivFun (foldFramedBasis31 A hA 1).equivFun
  LinearEquiv.trans (foldTotalParityEquiv31 A) (LinearEquiv.trans e foldJoinSumCoords31)

theorem foldFramedCoords_curved31 :
    (foldFramedCoords31 A hA).toLinearMap.comp (foldTotalCurved31 A) =
      (Matrix.toLin' (foldFramedFactor31 A hA).D).comp (foldFramedCoords31 A hA).toLinearMap := by
  apply LinearMap.ext
  intro x
  change foldFramedCoords31 A hA (foldTotalCurved31 A x) =
    (foldFramedFactor31 A hA).D.mulVec (foldFramedCoords31 A hA x)
  rw [foldFramedFactor_dblocks31 A hA,Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec,zero_add,add_zero]
  funext j
  rcases j with j|j
  · change
      (foldFramedBasis31 A hA 0).equivFun (foldTotalParityEquiv31 A (foldTotalCurved31 A x)).1 j =
        (foldFramedDBlock31 A hA 1 0 (by decide)).mulVec
          ((foldFramedBasis31 A hA 1).equivFun (foldTotalParityEquiv31 A x).2) j
    rw [foldTotalParity_curved31 A x]
    exact congrFun (LinearMap.toMatrix_mulVec_repr (foldFramedBasis31 A hA 1)
      (foldFramedBasis31 A hA 0) (foldParityRangeD31 A 1 0 (by decide))
      (foldTotalParityEquiv31 A x).2).symm j
  · change
      (foldFramedBasis31 A hA 1).equivFun (foldTotalParityEquiv31 A (foldTotalCurved31 A x)).2 j =
        (foldFramedDBlock31 A hA 0 1 (by decide)).mulVec
          ((foldFramedBasis31 A hA 0).equivFun (foldTotalParityEquiv31 A x).1) j
    rw [foldTotalParity_curved31 A x]
    exact congrFun (LinearMap.toMatrix_mulVec_repr (foldFramedBasis31 A hA 0)
      (foldFramedBasis31 A hA 1) (foldParityRangeD31 A 0 1 (by decide))
      (foldTotalParityEquiv31 A x).1).symm j

#print axioms foldFramedCoords31
#print axioms foldFramedCoords_curved31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
