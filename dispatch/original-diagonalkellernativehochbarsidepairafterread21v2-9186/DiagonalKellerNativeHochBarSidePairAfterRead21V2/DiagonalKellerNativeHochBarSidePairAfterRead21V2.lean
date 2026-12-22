import HigherReconstruction.DiagonalKellerNativeHochBarSidePairSites21

/-! Read one *actual* pure-merge occurrence at an arbitrary original
prefix. The shared dependent pair records the true target shape
as well as the resulting pure tensor, so no choice of target cast
or auxiliary normal form is involved. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable (N : Table.{u,max u v,w} k S)
variable {x a₀ a₁ a₂ y : S} {p j : ℤ}

private theorem nativeKellerSidePairAfter_tuple21 (v : NativeHochShape31 S a₂ y)
    (s : NativeHochShape31 S x a₀) (a : (N.hom a₁ a₂).X p) (b : (N.hom a₀ a₁).X j)
    (t : nativeHochTuple31 N s) :
    ∀ (w : nativeHochTuple31 N v) (d : ℤ),
    let P := nativeKellerSidePairAfter21 (a₁:=a₁) v s p j
    let J := nativeKellerSidePairFace21 N P d
    ⟨J.target,nativeKellerSidePairTuples21 N P d
      (nativeHochTupleAppend31 (L:=N) v (.cons (z:=a₂) p (.cons (z:=a₁) j s)) w (a,(b,t)))⟩ =
    (⟨nativeHochShapeAppend31 v (.cons (z:=a₂) (p+j) s),
      nativeHochTupleAppend31 (L:=N) v (.cons (z:=a₂) (p+j) s) w
        (twist (d+nativeHochDeg31 v+(p-1)) (N.m (rfl : p+j=p+j) a b),t)⟩ :
      Σ W : NativeHochShape31 S x y, nativeHochTuple31 N W) := by
  induction v with
  | nil =>
    intro w d
    have he : d+nativeHochDeg31 (.nil a₂)+ (p-1) = d+(p-1) := by
      change d+0+(p-1)=d+(p-1)
      omega
    rw [he]
    rfl
  | @cons y z g v ih =>
    intro w d
    let prepend :
        (Σ W : NativeHochShape31 S x y, nativeHochTuple31 N W) →
        (Σ W : NativeHochShape31 S x z, nativeHochTuple31 N W) :=
      fun W => ⟨.cons (z:=z) g W.1, (w.1,W.2)⟩
    have h := congrArg prepend (ih w.2 (d+(g-1)))
    have he : (d+(g-1))+nativeHochDeg31 v+(p-1) =
        d+nativeHochDeg31 (.cons (z:=z) g v)+(p-1) := by
      change (d+(g-1))+nativeHochDeg31 v+(p-1)=d+(g-1+nativeHochDeg31 v)+(p-1)
      omega
    rw [he] at h
    exact h

theorem nativeKellerSidePairAfter_tensor21 (v : NativeHochShape31 S a₂ y)
    (s : NativeHochShape31 S x a₀) (a : (N.hom a₁ a₂).X p) (b : (N.hom a₀ a₁).X j)
    (w : nativeHochTuple31 N v) (t : nativeHochTuple31 N s) (d : ℤ) :
    let W := nativeHochShapeAppend31 v (.cons (z:=a₂) p (.cons (z:=a₁) j s))
    let P := nativeKellerSidePairAfter21 (a₁:=a₁) v s p j
    let J := nativeKellerSidePairFace21 N P d
    ⟨J.target,J.linear (nativeHochPureTensor31 (L:=N) W
      (nativeHochTupleAppend31 (L:=N) v (.cons (z:=a₂) p (.cons (z:=a₁) j s)) w (a,(b,t))))⟩ =
    (⟨nativeHochShapeAppend31 v (.cons (z:=a₂) (p+j) s),
      nativeHochPureTensor31 (L:=N) (nativeHochShapeAppend31 v (.cons (z:=a₂) (p+j) s))
        (nativeHochTupleAppend31 (L:=N) v (.cons (z:=a₂) (p+j) s) w
          (twist (d+nativeHochDeg31 v+(p-1)) (N.m (rfl : p+j=p+j) a b),t))⟩ :
      Σ V : NativeHochShape31 S x y, (nativeHochTensor31 N V : Type (max u v))) := by
  intro W P J
  have hJ : J.linear (nativeHochPureTensor31 (L:=N) W
    (nativeHochTupleAppend31 (L:=N) v (.cons (z:=a₂) p (.cons (z:=a₁) j s)) w (a,(b,t)))) =
    nativeHochPureTensor31 (L:=N) J.target (nativeKellerSidePairTuples21 N P d
      (nativeHochTupleAppend31 (L:=N) v (.cons (z:=a₂) p (.cons (z:=a₁) j s)) w (a,(b,t)))) :=
    nativeKellerSidePairFace_pure21 N P d
      (nativeHochTupleAppend31 (L:=N) v (.cons (z:=a₂) p (.cons (z:=a₁) j s)) w (a,(b,t)))
  let tens :
      (Σ V : NativeHochShape31 S x y, nativeHochTuple31 N V) →
      (Σ V : NativeHochShape31 S x y, (nativeHochTensor31 N V : Type (max u v))) :=
    fun V => ⟨V.1,nativeHochPureTensor31 (L:=N) V.1 V.2⟩
  let pack (Y : nativeHochTensor31 N J.target) :
      Σ V : NativeHochShape31 S x y, (nativeHochTensor31 N V : Type (max u v)) := ⟨J.target,Y⟩
  exact (congrArg pack hJ).trans
    (congrArg tens (nativeKellerSidePairAfter_tuple21 N v s a b t w d))

#print axioms nativeKellerSidePairAfter_tensor21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
