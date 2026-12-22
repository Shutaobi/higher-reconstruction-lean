import HigherReconstruction.DiagonalWalkNativeHochTensorMap31

/-! A literally full original dg embedding is bijective on every
fixed homogeneous tensor of a composable shape. No cohomological
surjectivity is substituted for full degreewise linear bijectivity. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open TensorProduct
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable {F : L.Embedding M} {x y : S}
set_option maxHeartbeats 1390000
set_option synthInstance.maxHeartbeats 150000

theorem nativeHochTensorMap_bij31 (q : Total F) (s : NativeHochShape31 S x y) :
    Function.Bijective (nativeHochTensorMap31 F s) := by
  induction s with
  | nil => exact Function.bijective_id
  | @cons y z p s ih =>
      let A := LinearEquiv.ofBijective (F.push y z p) (q y z p)
      let B := LinearEquiv.ofBijective (nativeHochTensorMap31 F s) ih
      let E := TensorProduct.congr A B
      have hE : nativeHochTensorMap31 F (.cons (z:=z) p s)=E.toLinearMap := by
        apply TensorProduct.ext'
        intro a b
        change TensorProduct.map (F.push y z p) (nativeHochTensorMap31 F s) (a ⊗ₜ[k] b)=E (a ⊗ₜ[k] b)
        simp [E,A,B,TensorProduct.congr,TensorProduct.map_tmul]
      rw [hE]
      exact E.bijective

def nativeHochTensorMapEquiv31 (q : Total F) (s : NativeHochShape31 S x y) :
    nativeHochTensor31 L s ≃ₗ[k] nativeHochTensor31 M (nativeHochShapeMap31 F s) :=
  LinearEquiv.ofBijective (nativeHochTensorMap31 F s) (nativeHochTensorMap_bij31 q s)

theorem nativeHochTensorMapEquiv_pure31 (q : Total F) (s : NativeHochShape31 S x y)
    (a : nativeHochTuple31 L s) :
    nativeHochTensorMapEquiv31 q s (nativeHochPureTensor31 s a) =
      nativeHochPureTensor31 (nativeHochShapeMap31 F s) (nativeHochTupleMap31 F s a) :=
  nativeHochTensorMap_pure31 F s a

#print axioms nativeHochTensorMap_bij31
#print axioms nativeHochTensorMapEquiv_pure31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
