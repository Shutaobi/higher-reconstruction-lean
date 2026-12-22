import HigherReconstruction.HR67VdBOriginalLayerTensorEquiv

/-! The actual same-label successor on a pair of balanced factors. The
underlying tensor map is TensorProduct.map, with its genuine inverse.
This is a linear, fixed-length assertion, not multiplication on completions. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped Classical TensorProduct

universe u
variable {k I J X U : Type u} [Field k] [Fintype I] [Fintype J]
  [AddCommGroup X] [Module (I → k) X] [AddCommGroup U] [Module (I → k) U]
  (q : GradedQuiver I J) (n : ℕ)

variable
  (head :
    letI := endpointModule (k:=k) q.dst
    X ≃ₗ[I → k] (J → k))
  (tail :
    letI := endpointModule (k:=k) (originalWordStart q n)
    U ≃ₗ[I → k] (OriginalLengthWord q n → k))

def vdBSameBalancedSuccessor :
    letI := endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
    (X ⊗[I → k] U) ≃ₗ[I → k] (OriginalLengthWord q (n+1) → k) := by
  letI : Module (I → k) (J → k) := endpointModule (k:=k) q.dst
  letI : Module (I → k) (OriginalLengthWord q n → k) := endpointModule (k:=k) (originalWordStart q n)
  letI : Module (I → k) (OriginalLengthWord q (n+1) → k) := endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
  exact (TensorProduct.congr head tail).trans (vdBOriginalLayerTensorEquiv (k:=k) q n)

theorem vdBSameBalancedSuccessor_toLinearMap :
    letI := endpointModule (k:=k) q.dst
    letI := endpointModule (k:=k) (originalWordStart q n)
    letI := endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
    (vdBSameBalancedSuccessor q n head tail).toLinearMap =
      (vdBOriginalLayerTensorEquiv (k:=k) q n).toLinearMap.comp
        (TensorProduct.map head.toLinearMap tail.toLinearMap) := rfl

theorem vdBSameBalancedSuccessor_tmul (x : X) (y : U) (p : OriginalWordJunction q n) :
    letI := endpointModule (k:=k) q.dst
    letI := endpointModule (k:=k) (originalWordStart q n)
    letI := endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
    vdBSameBalancedSuccessor q n head tail (x ⊗ₜ[I → k] y) (originalJunctionEquiv q n p) =
      head x p.val.1 * tail y p.val.2 := by
  letI : Module (I → k) (J → k) := endpointModule (k:=k) q.dst
  letI : Module (I → k) (OriginalLengthWord q n → k) := endpointModule (k:=k) (originalWordStart q n)
  letI : Module (I → k) (OriginalLengthWord q (n+1) → k) := endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
  change (vdBOriginalLayerTensorEquiv (k:=k) q n).toLinearMap
    (head x ⊗ₜ[I → k] tail y) (originalJunctionEquiv q n p) =
      head x p.val.1 * tail y p.val.2
  exact vdBOriginalLayerTensorEquiv_tmul (k:=k) q n (head x) (tail y) p

#print axioms vdBSameBalancedSuccessor
#print axioms vdBSameBalancedSuccessor_toLinearMap
#print axioms vdBSameBalancedSuccessor_tmul
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
