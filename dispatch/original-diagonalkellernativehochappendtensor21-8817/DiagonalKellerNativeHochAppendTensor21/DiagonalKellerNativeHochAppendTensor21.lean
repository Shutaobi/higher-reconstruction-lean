import HigherReconstruction.DiagonalWalkNativeHochTensor31
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Reassociate the actual homogeneous native tensors at a chosen
ordered split. The empty prefix uses the existing lifted ground-field
factor, and a nonempty prefix uses the usual tensor associator.
The theorem reads the original tuple append on every pure tensor. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,max u v,w} k S} {x y z : S}

def nativeHochAppendTensorEquiv21 (pfx : NativeHochShape31 S y z)
    (sfx : NativeHochShape31 S x y) :
    (nativeHochTensor31 L pfx ⊗[k] nativeHochTensor31 L sfx) ≃ₗ[k]
      nativeHochTensor31 L (nativeHochShapeAppend31 pfx sfx) :=
  NativeHochShape31.rec
    (motive:=fun _ q =>
      (nativeHochTensor31 L q ⊗[k] nativeHochTensor31 L sfx) ≃ₗ[k]
        nativeHochTensor31 L (nativeHochShapeAppend31 q sfx))
    ((TensorProduct.congr (show ULift.{v} k ≃ₗ[k] k from ULift.moduleEquiv)
        (LinearEquiv.refl k (nativeHochTensor31 L sfx))).trans
      (TensorProduct.lid k (nativeHochTensor31 L sfx)))
    (fun {y z} p q ih =>
      (TensorProduct.assoc k ((L.hom y z).X p) (nativeHochTensor31 L q)
        (nativeHochTensor31 L sfx)).trans
        (TensorProduct.congr (LinearEquiv.refl k ((L.hom y z).X p)) ih)) pfx

theorem nativeHochAppendTensorEquiv_pure21 (pfx : NativeHochShape31 S y z)
    (sfx : NativeHochShape31 S x y) : ∀ (a : nativeHochTuple31 L pfx) (b : nativeHochTuple31 L sfx),
    nativeHochAppendTensorEquiv21 (L:=L) pfx sfx
      (nativeHochPureTensor31 (L:=L) pfx a ⊗ₜ[k] nativeHochPureTensor31 (L:=L) sfx b) =
    nativeHochPureTensor31 (L:=L) (nativeHochShapeAppend31 pfx sfx)
      (nativeHochTupleAppend31 pfx sfx a b) := by
  induction pfx with
  | nil =>
    intro a b
    exact one_smul k (nativeHochPureTensor31 (L:=L) sfx b)
  | @cons y z p q ih =>
    intro a b
    change TensorProduct.congr (LinearEquiv.refl k ((L.hom y z).X p))
        (nativeHochAppendTensorEquiv21 (L:=L) q sfx)
        (TensorProduct.assoc k ((L.hom y z).X p) (nativeHochTensor31 L q)
          (nativeHochTensor31 L sfx)
          ((a.1 ⊗ₜ[k] nativeHochPureTensor31 (L:=L) q a.2) ⊗ₜ[k]
            nativeHochPureTensor31 (L:=L) sfx b)) =
      a.1 ⊗ₜ[k] nativeHochPureTensor31 (L:=L) (nativeHochShapeAppend31 q sfx)
        (nativeHochTupleAppend31 q sfx a.2 b)
    rw [TensorProduct.assoc_tmul,TensorProduct.congr_tmul,LinearEquiv.refl_apply,ih]

#print axioms nativeHochAppendTensorEquiv21
#print axioms nativeHochAppendTensorEquiv_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
