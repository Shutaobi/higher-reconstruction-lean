import HigherReconstruction.DiagonalKellerNativeHochAppendTensor21

/-! Separate the original final slot of a homogeneous side tensor
using append, then remove only the actual lifted ground-field
factor of its singleton. This keeps the preceding tensor and letter
in the original order, including an empty preceding shape. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}

def nativeHochSingletonTensorEquiv21 (N : Table.{u,max u v,w} k S) (x a : S) (p : ℤ) :
    nativeHochTensor31 N (.cons (z:=a) p (.nil x)) ≃ₗ[k] (N.hom x a).X p :=
  (TensorProduct.congr (LinearEquiv.refl k ((N.hom x a).X p))
    (show ULift.{v} k ≃ₗ[k] k from ULift.moduleEquiv)).trans
      (TensorProduct.rid k ((N.hom x a).X p))

theorem nativeHochSingletonTensorEquiv_pure21 (N : Table.{u,max u v,w} k S) {x a : S} {p : ℤ}
    (b : (N.hom x a).X p) :
    nativeHochSingletonTensorEquiv21 N x a p
      (nativeHochPureTensor31 (L:=N) (.cons (z:=a) p (.nil x)) (b,PUnit.unit)) = b := by
  change TensorProduct.rid k ((N.hom x a).X p)
      (TensorProduct.congr (LinearEquiv.refl k ((N.hom x a).X p))
        (show ULift.{v} k ≃ₗ[k] k from ULift.moduleEquiv) (b ⊗ₜ[k] ULift.up.{v} (1 : k))) = b
  rw [TensorProduct.congr_tmul,LinearEquiv.refl_apply,TensorProduct.rid_tmul]
  exact one_smul k b

def nativeHochLastTensorSplit21 (N : Table.{u,max u v,w} k S) {a y : S}
    (v : NativeHochShape31 S a y) (x : S) (p : ℤ) :
    nativeHochTensor31 N (nativeHochShapeAppend31 v (.cons (z:=a) p (.nil x))) ≃ₗ[k]
      (nativeHochTensor31 N v ⊗[k] (N.hom x a).X p) :=
  (nativeHochAppendTensorEquiv21 (L:=N) v (.cons (z:=a) p (.nil x))).symm.trans
    (TensorProduct.congr (LinearEquiv.refl k (nativeHochTensor31 N v)) (nativeHochSingletonTensorEquiv21 N x a p))

theorem nativeHochLastTensorSplit_pure21 (N : Table.{u,max u v,w} k S) {a y x : S} {p : ℤ}
    (v : NativeHochShape31 S a y) (c : nativeHochTuple31 N v) (b : (N.hom x a).X p) :
    nativeHochLastTensorSplit21 N v x p
      (nativeHochPureTensor31 (L:=N) (nativeHochShapeAppend31 v (.cons (z:=a) p (.nil x)))
        (nativeHochTupleAppend31 v (.cons (z:=a) p (.nil x)) c (b,PUnit.unit))) =
      nativeHochPureTensor31 (L:=N) v c ⊗ₜ[k] b := by
  rw [← nativeHochAppendTensorEquiv_pure21 (L:=N) v (.cons (z:=a) p (.nil x)) c (b,PUnit.unit)]
  let E := nativeHochAppendTensorEquiv21 (L:=N) v (.cons (z:=a) p (.nil x))
  let A := nativeHochPureTensor31 (L:=N) v c
  change TensorProduct.congr (LinearEquiv.refl k (nativeHochTensor31 N v)) (nativeHochSingletonTensorEquiv21 N x a p)
      (E.symm (E (A ⊗ₜ[k] nativeHochPureTensor31 (L:=N) (.cons (z:=a) p (.nil x)) (b,PUnit.unit)))) =
    A ⊗ₜ[k] b
  rw [LinearEquiv.symm_apply_apply,TensorProduct.congr_tmul,LinearEquiv.refl_apply,nativeHochSingletonTensorEquiv_pure21]

#print axioms nativeHochSingletonTensorEquiv_pure21
#print axioms nativeHochLastTensorSplit_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
