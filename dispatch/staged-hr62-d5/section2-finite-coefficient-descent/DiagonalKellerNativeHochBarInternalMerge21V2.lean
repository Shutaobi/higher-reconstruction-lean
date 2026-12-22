import HigherReconstruction.DiagonalKellerNativeHochAppendTensor21

/-! A genuine internal face of the independent two-sided bar: on the
original homogeneous side slots, merge sa,sb to
(-1)^(|a|-1)s(ab). The outer degree plus the processed side walk
accounts for crossing the preceding tensor slots. The actual shape
append equivalence places this face inside any length side word. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}

def nativeKellerBarSlotMerge21 (N : Table.{u,max u v,w} k S) {a₀ a₁ a₂ : S}
    (d p j : ℤ) :
    ((N.hom a₁ a₂).X p ⊗[k] (N.hom a₀ a₁).X j) →ₗ[k] (N.hom a₀ a₂).X (p+j) :=
  let μ := TensorProduct.lift (N.m (a:=a₀) (b:=a₁) (c:=a₂) (rfl : p+j=p+j))
  if (d+(p-1))%2=0 then μ else -μ

theorem nativeKellerBarSlotMerge_tmul21 (N : Table.{u,max u v,w} k S) {a₀ a₁ a₂ : S}
    (d : ℤ) {p j : ℤ} (x : (N.hom a₁ a₂).X p) (y : (N.hom a₀ a₁).X j) :
    nativeKellerBarSlotMerge21 N d p j (x ⊗ₜ[k] y) =
      twist (d+(p-1)) (N.m (rfl : p+j=p+j) x y) := by
  by_cases e : (d+(p-1))%2=0
  · simp only [nativeKellerBarSlotMerge21,twist,if_pos e,TensorProduct.lift.tmul]
  · simp only [nativeKellerBarSlotMerge21,twist,if_neg e,LinearMap.neg_apply,TensorProduct.lift.tmul]

private def nativeKellerBarSplitMerge21 (N : Table.{u,max u v,w} k S) {c a₀ a₁ a₂ a₃ : S}
    (v : NativeHochShape31 S a₂ a₃) (w : NativeHochShape31 S c a₀) (d p j : ℤ) :
    (nativeHochTensor31 N v ⊗[k] ((N.hom a₁ a₂).X p ⊗[k]
      ((N.hom a₀ a₁).X j ⊗[k] nativeHochTensor31 N w))) →ₗ[k]
    (nativeHochTensor31 N v ⊗[k] ((N.hom a₀ a₂).X (p+j) ⊗[k] nativeHochTensor31 N w)) :=
  TensorProduct.map LinearMap.id
    ((TensorProduct.map (nativeKellerBarSlotMerge21 N (d+nativeHochDeg31 v) p j) LinearMap.id).comp
      (TensorProduct.assoc k ((N.hom a₁ a₂).X p) ((N.hom a₀ a₁).X j)
        (nativeHochTensor31 N w)).symm.toLinearMap)

private theorem nativeKellerBarSplitMerge_tmul21 (N : Table.{u,max u v,w} k S)
    {c a₀ a₁ a₂ a₃ : S} (v : NativeHochShape31 S a₂ a₃) (w : NativeHochShape31 S c a₀)
    (d : ℤ) {p j : ℤ} (a : nativeHochTensor31 N v)
    (x : (N.hom a₁ a₂).X p) (y : (N.hom a₀ a₁).X j) (b : nativeHochTensor31 N w) :
    nativeKellerBarSplitMerge21 N v w d p j (a ⊗ₜ[k] (x ⊗ₜ[k] (y ⊗ₜ[k] b))) =
      a ⊗ₜ[k] (twist (d+nativeHochDeg31 v+(p-1)) (N.m (rfl : p+j=p+j) x y) ⊗ₜ[k] b) := by
  simp only [nativeKellerBarSplitMerge21,TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,TensorProduct.assoc_symm_tmul,nativeKellerBarSlotMerge_tmul21]

def nativeKellerBarInternalMerge21 (N : Table.{u,max u v,w} k S) {c a₀ a₁ a₂ a₃ : S}
    (v : NativeHochShape31 S a₂ a₃) (w : NativeHochShape31 S c a₀) (d p j : ℤ) :
    nativeHochTensor31 N (nativeHochShapeAppend31 v (.cons (z:=a₂) p (.cons (z:=a₁) j w))) →ₗ[k]
    nativeHochTensor31 N (nativeHochShapeAppend31 v (.cons (z:=a₂) (p+j) w)) :=
  let before := nativeHochAppendTensorEquiv21 (L:=N) v (.cons (z:=a₂) p (.cons (z:=a₁) j w))
  let after := nativeHochAppendTensorEquiv21 (L:=N) v (.cons (z:=a₂) (p+j) w)
  after.toLinearMap.comp ((nativeKellerBarSplitMerge21 N v w d p j).comp before.symm.toLinearMap)

theorem nativeKellerBarInternalMerge_pure21 (N : Table.{u,max u v,w} k S) {c a₀ a₁ a₂ a₃ : S}
    (v : NativeHochShape31 S a₂ a₃) (w : NativeHochShape31 S c a₀)
    (d : ℤ) {p j : ℤ} (a : nativeHochTuple31 N v)
    (x : (N.hom a₁ a₂).X p) (y : (N.hom a₀ a₁).X j) (b : nativeHochTuple31 N w) :
    nativeKellerBarInternalMerge21 N v w d p j
      (nativeHochPureTensor31 (L:=N) (nativeHochShapeAppend31 v (.cons (z:=a₂) p (.cons (z:=a₁) j w)))
        (nativeHochTupleAppend31 v (.cons (z:=a₂) p (.cons (z:=a₁) j w)) a (x,(y,b)))) =
      nativeHochPureTensor31 (L:=N) (nativeHochShapeAppend31 v (.cons (z:=a₂) (p+j) w))
        (nativeHochTupleAppend31 v (.cons (z:=a₂) (p+j) w) a
          (twist (d+nativeHochDeg31 v+(p-1)) (N.m (rfl : p+j=p+j) x y),b)) := by
  rw [← nativeHochAppendTensorEquiv_pure21 (L:=N) v (.cons (z:=a₂) p (.cons (z:=a₁) j w)) a (x,(y,b)),
    ← nativeHochAppendTensorEquiv_pure21 (L:=N) v (.cons (z:=a₂) (p+j) w) a
      (twist (d+nativeHochDeg31 v+(p-1)) (N.m (rfl : p+j=p+j) x y),b)]
  let A := nativeHochPureTensor31 (L:=N) v a
  let B := nativeHochPureTensor31 (L:=N) w b
  let before := nativeHochAppendTensorEquiv21 (L:=N) v (.cons (z:=a₂) p (.cons (z:=a₁) j w))
  let after := nativeHochAppendTensorEquiv21 (L:=N) v (.cons (z:=a₂) (p+j) w)
  change after
      (nativeKellerBarSplitMerge21 N v w d p j
        (before.symm (before (A ⊗ₜ[k] (x ⊗ₜ[k] (y ⊗ₜ[k] B)))))) =
    after (A ⊗ₜ[k] (twist (d+nativeHochDeg31 v+(p-1)) (N.m (rfl : p+j=p+j) x y) ⊗ₜ[k] B))
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg after (nativeKellerBarSplitMerge_tmul21 N v w d A x y B)

theorem nativeKellerBarInternalMerge_degree21 {c a₀ a₁ a₂ a₃ : S} (v : NativeHochShape31 S a₂ a₃)
    (w : NativeHochShape31 S c a₀) (p j : ℤ) :
    nativeHochDeg31 (nativeHochShapeAppend31 v (.cons (z:=a₂) (p+j) w)) =
      nativeHochDeg31 (nativeHochShapeAppend31 v (.cons (z:=a₂) p (.cons (z:=a₁) j w)))+1 := by
  rw [nativeHochShapeAppend_deg31,nativeHochShapeAppend_deg31]
  change nativeHochDeg31 v+(p+j-1+nativeHochDeg31 w) =
    nativeHochDeg31 v+(p-1+(j-1+nativeHochDeg31 w))+1
  omega

#print axioms nativeKellerBarSlotMerge_tmul21
#print axioms nativeKellerBarInternalMerge_pure21
#print axioms nativeKellerBarInternalMerge_degree21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
