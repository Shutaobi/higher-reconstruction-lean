import HigherReconstruction.HR67VdBOriginalLengthBalancedMap
import HigherReconstruction.HR67VdBOriginalNativeLengthProductCut

/-! Extensionality on the actual length-n/length-m balanced tensor.
The native product on pure tensors and uniqueness of its linear
extension are separate from any claim about an external completion. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (n m : ℕ)

theorem vdBOriginalLengthBalancedMap_native_tmul
    (x : OriginalLengthWord q n → k) (y : OriginalLengthWord q m → k) :
    letI := endpointModule (k:=k) (originalWordFinish q n)
    letI := endpointModule (k:=k) (originalWordStart q m)
    letI := endpointModule (k:=k) (vdBOriginalLengthCutMiddle q n m)
    vdBOriginalLengthBalancedMap (k:=k) q n m (x ⊗ₜ[I → k] y) =
      originalNativeLengthProduct q x y := by
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordFinish q n)
  letI : Module (I → k) (OriginalLengthWord q m → k) :=
    endpointModule (k:=k) (originalWordStart q m)
  letI : Module (I → k) (OriginalLengthWord q (n+m) → k) :=
    endpointModule (k:=k) (vdBOriginalLengthCutMiddle q n m)
  funext p
  exact (vdBOriginalLengthBalancedMap_tmul q n m x y p).trans
    (vdBOriginalNativeLengthProduct_read_cut q n m x y p).symm

theorem vdBOriginalLengthBalancedMap_unique :
    letI := endpointModule (k:=k) (originalWordFinish q n)
    letI := endpointModule (k:=k) (originalWordStart q m)
    letI := endpointModule (k:=k) (vdBOriginalLengthCutMiddle q n m)
    ∀ T : ((OriginalLengthWord q n → k) ⊗[I → k] (OriginalLengthWord q m → k)) →ₗ[I → k]
      (OriginalLengthWord q (n+m) → k),
      (∀ (x : OriginalLengthWord q n → k) (y : OriginalLengthWord q m → k)
        (p : OriginalLengthWord q (n+m)),
          T (x ⊗ₜ[I → k] y) p = originalNativeLengthProduct q x y p) →
      T = vdBOriginalLengthBalancedMap (k:=k) q n m := by
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordFinish q n)
  letI : Module (I → k) (OriginalLengthWord q m → k) :=
    endpointModule (k:=k) (originalWordStart q m)
  letI : Module (I → k) (OriginalLengthWord q (n+m) → k) :=
    endpointModule (k:=k) (vdBOriginalLengthCutMiddle q n m)
  intro T hT
  apply TensorProduct.ext'
  intro x y
  exact (funext (hT x y)).trans (vdBOriginalLengthBalancedMap_native_tmul q n m x y).symm

#print axioms vdBOriginalLengthBalancedMap_native_tmul
#print axioms vdBOriginalLengthBalancedMap_unique
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
