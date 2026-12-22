import HigherReconstruction.DiagonalKellerNativeHochAppendTensor21
import HigherReconstruction.DiagonalKellerNativeGraphPureTensorEquiv21
import HigherReconstruction.DiagonalKellerNativeGraphMixedShape21

/-! Literal fixed homogeneous coefficient of Keller's two-sided bar.
The middle tensor factor is the original, unsuspended P_F entry.
The inverse side is the same native graph tensor at the canonical
one-P shape already used in the signed differential. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)
variable {a a₁ : S} {b₀ b : T}

def nativeGraphKellerMixedTensorEquiv21 (v : NativeHochShape31 S a a₁) (p : ℤ)
    (u : NativeHochShape31 T b₀ b) :
    (nativeHochTensor31 L v ⊗[k] ((M.hom b (F.obj a)).X p ⊗[k] nativeHochTensor31 M u)) ≃ₗ[k]
      nativeHochTensor31 (glue F) (nativeGraphMixedShape21 F v p u) :=
  (TensorProduct.congr (nativeGraphLeftTensorEquiv21 F v)
      (TensorProduct.congr (LinearEquiv.refl k ((M.hom b (F.obj a)).X p))
        (nativeGraphRightTensorEquiv21 F u))).trans
    (nativeHochAppendTensorEquiv21 (L:=glue F) (nativeHochShapeMap31 (left F) v)
      (.cons (z:=Sum.inl a) p (nativeHochShapeMap31 (right F) u)))

theorem nativeGraphKellerMixedTensorEquiv_pure21 (v : NativeHochShape31 S a a₁) {p : ℤ}
    (u : NativeHochShape31 T b₀ b) (x : nativeHochTuple31 L v)
    (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u) :
    nativeGraphKellerMixedTensorEquiv21 F v p u
      (nativeHochPureTensor31 (L:=L) v x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u y)) =
      nativeHochPureTensor31 (L:=glue F) (nativeGraphMixedShape21 F v p u)
        (nativeGraphMixedTuple21 F v u x z y) := by
  let V := nativeHochShapeMap31 (left F) v
  let U := nativeHochShapeMap31 (right F) u
  let D := NativeHochShape31.cons (z:=Sum.inl a) p U
  change nativeHochAppendTensorEquiv21 (L:=glue F) V D
    (TensorProduct.congr (nativeGraphLeftTensorEquiv21 F v)
      (TensorProduct.congr (LinearEquiv.refl k ((M.hom b (F.obj a)).X p))
        (nativeGraphRightTensorEquiv21 F u))
      (nativeHochPureTensor31 (L:=L) v x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u y))) = _
  rw [TensorProduct.congr_tmul,TensorProduct.congr_tmul,LinearEquiv.refl_apply,
    nativeGraphLeftTensorEquiv_pure21,nativeGraphRightTensorEquiv_pure21]
  exact nativeHochAppendTensorEquiv_pure21 (L:=glue F) V D
    (nativeHochTupleMap31 (left F) v x) (z,nativeHochTupleMap31 (right F) u y)

#print axioms nativeGraphKellerMixedTensorEquiv21
#print axioms nativeGraphKellerMixedTensorEquiv_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
