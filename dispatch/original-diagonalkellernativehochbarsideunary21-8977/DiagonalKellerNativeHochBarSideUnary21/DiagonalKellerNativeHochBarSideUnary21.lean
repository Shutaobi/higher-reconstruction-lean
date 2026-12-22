import HigherReconstruction.DiagonalKellerNativeHochAppendTensor21

/-! Independent unary face on an original suspended A or B slot.
The slot itself uses d(sa)=-s(da); the exponent includes the actual
degree preceding the selected slot. Append tensor equivalences
place it within a side word without changing any other letter. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}

def nativeKellerBarSideSlotD21 (N : Table.{u,max u v,w} k S) {a b : S} (d p : ℤ) :
    (N.hom a b).X p →ₗ[k] (N.hom a b).X (p+1) :=
  if d%2=0 then -((N.hom a b).d p) else (N.hom a b).d p

theorem nativeKellerBarSideSlotD_apply21 (N : Table.{u,max u v,w} k S) {a b : S}
    (d : ℤ) {p : ℤ} (x : (N.hom a b).X p) :
    nativeKellerBarSideSlotD21 N d p x = -twist d ((N.hom a b).d p x) := by
  by_cases hd : d%2=0
  · simp only [nativeKellerBarSideSlotD21,twist,if_pos hd,LinearMap.neg_apply]
  · simp only [nativeKellerBarSideSlotD21,twist,if_neg hd,neg_neg]

def nativeKellerBarSideUnary21 (N : Table.{u,max u v,w} k S) {c a₀ a₁ a₂ : S}
    (v : NativeHochShape31 S a₁ a₂) (w : NativeHochShape31 S c a₀) (d p : ℤ) :
    nativeHochTensor31 N (nativeHochShapeAppend31 v (.cons (z:=a₁) p w)) →ₗ[k]
    nativeHochTensor31 N (nativeHochShapeAppend31 v (.cons (z:=a₁) (p+1) w)) :=
  let before := nativeHochAppendTensorEquiv21 (L:=N) v (.cons (z:=a₁) p w)
  let after := nativeHochAppendTensorEquiv21 (L:=N) v (.cons (z:=a₁) (p+1) w)
  let D : (nativeHochTensor31 N v ⊗[k] ((N.hom a₀ a₁).X p ⊗[k] nativeHochTensor31 N w)) →ₗ[k]
      (nativeHochTensor31 N v ⊗[k] ((N.hom a₀ a₁).X (p+1) ⊗[k] nativeHochTensor31 N w)) :=
    TensorProduct.map LinearMap.id
      (TensorProduct.map (nativeKellerBarSideSlotD21 N (d+nativeHochDeg31 v) p) LinearMap.id)
  after.toLinearMap.comp (D.comp before.symm.toLinearMap)

theorem nativeKellerBarSideUnary_pure21 (N : Table.{u,max u v,w} k S) {c a₀ a₁ a₂ : S}
    (v : NativeHochShape31 S a₁ a₂) (w : NativeHochShape31 S c a₀)
    (d : ℤ) {p : ℤ} (a : nativeHochTuple31 N v) (x : (N.hom a₀ a₁).X p)
    (b : nativeHochTuple31 N w) :
    nativeKellerBarSideUnary21 N v w d p
      (nativeHochPureTensor31 (L:=N) (nativeHochShapeAppend31 v (.cons (z:=a₁) p w))
        (nativeHochTupleAppend31 v (.cons (z:=a₁) p w) a (x,b))) =
      nativeHochPureTensor31 (L:=N) (nativeHochShapeAppend31 v (.cons (z:=a₁) (p+1) w))
        (nativeHochTupleAppend31 v (.cons (z:=a₁) (p+1) w) a
          (-twist (d+nativeHochDeg31 v) ((N.hom a₀ a₁).d p x),b)) := by
  rw [← nativeHochAppendTensorEquiv_pure21 (L:=N) v (.cons (z:=a₁) p w) a (x,b),
    ← nativeHochAppendTensorEquiv_pure21 (L:=N) v (.cons (z:=a₁) (p+1) w) a
      (-twist (d+nativeHochDeg31 v) ((N.hom a₀ a₁).d p x),b)]
  let A := nativeHochPureTensor31 (L:=N) v a
  let B := nativeHochPureTensor31 (L:=N) w b
  let before := nativeHochAppendTensorEquiv21 (L:=N) v (.cons (z:=a₁) p w)
  let after := nativeHochAppendTensorEquiv21 (L:=N) v (.cons (z:=a₁) (p+1) w)
  let D : (nativeHochTensor31 N v ⊗[k] ((N.hom a₀ a₁).X p ⊗[k] nativeHochTensor31 N w)) →ₗ[k]
      (nativeHochTensor31 N v ⊗[k] ((N.hom a₀ a₁).X (p+1) ⊗[k] nativeHochTensor31 N w)) :=
    TensorProduct.map LinearMap.id
      (TensorProduct.map (nativeKellerBarSideSlotD21 N (d+nativeHochDeg31 v) p) LinearMap.id)
  change after (D (before.symm (before (A ⊗ₜ[k] (x ⊗ₜ[k] B))))) =
    after (A ⊗ₜ[k] ((-twist (d+nativeHochDeg31 v) ((N.hom a₀ a₁).d p x)) ⊗ₜ[k] B))
  rw [LinearEquiv.symm_apply_apply]
  have hD : D (A ⊗ₜ[k] (x ⊗ₜ[k] B)) =
      A ⊗ₜ[k] ((-twist (d+nativeHochDeg31 v) ((N.hom a₀ a₁).d p x)) ⊗ₜ[k] B) := by
    simp only [D,TensorProduct.map_tmul,LinearMap.id_apply,nativeKellerBarSideSlotD_apply21]
  exact congrArg after hD

theorem nativeKellerBarSideUnary_degree21 {c a₀ a₁ a₂ : S} (v : NativeHochShape31 S a₁ a₂)
    (w : NativeHochShape31 S c a₀) (p : ℤ) :
    nativeHochDeg31 (nativeHochShapeAppend31 v (.cons (z:=a₁) (p+1) w)) =
      nativeHochDeg31 (nativeHochShapeAppend31 v (.cons (z:=a₁) p w))+1 := by
  rw [nativeHochShapeAppend_deg31,nativeHochShapeAppend_deg31]
  change nativeHochDeg31 v+(p+1-1+nativeHochDeg31 w)=nativeHochDeg31 v+(p-1+nativeHochDeg31 w)+1
  omega

#print axioms nativeKellerBarSideSlotD_apply21
#print axioms nativeKellerBarSideUnary_pure21
#print axioms nativeKellerBarSideUnary_degree21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
