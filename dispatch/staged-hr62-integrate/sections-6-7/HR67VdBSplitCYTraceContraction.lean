import HigherReconstruction.HR67VdBActualForwardReverseTensorWord

/-! The mixed coevaluation of a normalized degree-three model in split
coordinates: Y is the degree -1 space and X the degree 0 space. The
inputs are the opposite-corner tensors of that one coevaluation. No
external model, comparison, or nondegeneracy is constructed here. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open scoped Classical BigOperators TensorProduct

universe u
variable {k I X Y : Type u} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (LX RX : (I → k) →ₐ[k] Module.End k X)
  (LY RY : (I → k) →ₐ[k] Module.End k Y)

private def vdBSplitCYContractPair (x : X) (y : Y) : (X →ₗ[k] k) →ₗ[k] Y where
  toFun f := f x • y
  map_add' f g := by
    change (f x + g x) • y = f x • y + g x • y
    exact add_smul _ _ _
  map_smul' c f := by
    change (c * f x) • y = c • (f x • y)
    exact mul_smul _ _ _

/-- Contract the degree-zero factor of a tensor in the actual pair
of opposite corners. Tensor order is Y then X. -/
def vdBSplitCYTraceCornerContract (i j : I) :
    (VdBActualReverseCorners LY RY i j ⊗[k] VdBActualForwardCorners LX RX i j) →ₗ[k]
      ((X →ₗ[k] k) →ₗ[k] Y) :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun (y : VdBActualReverseCorners LY RY i j) (x : VdBActualForwardCorners LX RX i j) =>
      vdBSplitCYContractPair x.val y.val)
    (by
      intro y z x
      apply LinearMap.ext
      intro f
      change f x.val • (y.val + z.val) = f x.val • y.val + f x.val • z.val
      exact smul_add _ _ _)
    (by
      intro c y x
      apply LinearMap.ext
      intro f
      change f x.val • (c • y.val) = c • (f x.val • y.val)
      exact smul_comm _ _ _)
    (by
      intro y x z
      apply LinearMap.ext
      intro f
      change f (x.val + z.val) • y.val = f x.val • y.val + f z.val • y.val
      rw [map_add, add_smul])
    (by
      intro c y x
      apply LinearMap.ext
      intro f
      change f (c • x.val) • y.val = c • (f x.val • y.val)
      exact (congrArg (fun v : k => v • y.val) (map_smul f c x.val)).trans (mul_smul _ _ _)))

theorem vdBSplitCYTraceCornerContract_tmul (i j : I)
    (y : VdBActualReverseCorners LY RY i j) (x : VdBActualForwardCorners LX RX i j)
    (f : X →ₗ[k] k) :
    vdBSplitCYTraceCornerContract LX RX LY RY i j (y ⊗ₜ[k] x) f = f x.val • y.val := by
  rw [vdBSplitCYTraceCornerContract, TensorProduct.lift.tmul]
  all_goals rfl

/-- With split trace of weight one on each original vertex, contract the
same mixed coevaluation by summing its actual ordered blocks. -/
def vdBSplitCYTraceContract [Fintype I]
    (t : ∀ i j : I, VdBActualReverseCorners LY RY i j ⊗[k] VdBActualForwardCorners LX RX i j) :
    (X →ₗ[k] k) →ₗ[k] Y :=
  ∑ i : I, ∑ j : I, vdBSplitCYTraceCornerContract LX RX LY RY i j (t i j)

theorem vdBSplitCYTraceContract_read [Fintype I]
    (t : ∀ i j : I, VdBActualReverseCorners LY RY i j ⊗[k] VdBActualForwardCorners LX RX i j)
    (f : X →ₗ[k] k) :
    vdBSplitCYTraceContract LX RX LY RY t f =
      ∑ i : I, ∑ j : I, vdBSplitCYTraceCornerContract LX RX LY RY i j (t i j) f := by
  simp only [vdBSplitCYTraceContract, LinearMap.sum_apply]

#print axioms vdBSplitCYTraceCornerContract_tmul
#print axioms vdBSplitCYTraceContract_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
