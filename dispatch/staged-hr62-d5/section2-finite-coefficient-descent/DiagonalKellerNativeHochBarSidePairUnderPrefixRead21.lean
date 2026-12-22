import HigherReconstruction.DiagonalKellerNativeHochBarSidePairUnderPrefix21

/-! Exact tensor read of any original suffix pair, not only the first
suffix pair, under a given original prefix. The target remains the
same prefix appended to the actual suffix target and the input
prefix tuple is unchanged. The local phase is shifted by exactly
the suspended degree of the preceding shape. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable (N : Table.{u,max u v,w} k S)

theorem nativeKellerSidePairUnderPrefix_tuple21 {x a y : S}
    (v : NativeHochShape31 S a y) {s : NativeHochShape31 S x a}
    (J : NativeKellerSidePairSite21 s) (t : nativeHochTuple31 N s) :
    ∀ (w : nativeHochTuple31 N v) (d : ℤ),
    let A := nativeKellerSidePairUnderPrefix21 v J
    let f := nativeKellerSidePairFace21 N A d
    let g := nativeKellerSidePairFace21 N J (d+nativeHochDeg31 v)
    (⟨f.target,nativeKellerSidePairTuples21 N A d (nativeHochTupleAppend31 (L:=N) v s w t)⟩ :
      Σ Q : NativeHochShape31 S x y, nativeHochTuple31 N Q) =
    ⟨nativeHochShapeAppend31 v g.target,
      nativeHochTupleAppend31 (L:=N) v g.target w
        (nativeKellerSidePairTuples21 N J (d+nativeHochDeg31 v) t)⟩ := by
  induction v with
  | nil =>
    intro w d
    let pack (q : ℤ) : Σ W : NativeHochShape31 S x a, nativeHochTuple31 N W :=
      ⟨(nativeKellerSidePairFace21 N J q).target,nativeKellerSidePairTuples21 N J q t⟩
    change pack d=pack (d+nativeHochDeg31 (.nil a))
    exact congrArg pack (add_zero d).symm
  | @cons y z p v ih =>
    intro w d
    let prepend :
        (Σ Q : NativeHochShape31 S x y, nativeHochTuple31 N Q) →
        (Σ Q : NativeHochShape31 S x z, nativeHochTuple31 N Q) :=
      fun u => ⟨.cons (z:=z) p u.1,(w.1,u.2)⟩
    let pack (q : ℤ) : Σ Q : NativeHochShape31 S x z, nativeHochTuple31 N Q :=
      let g := nativeKellerSidePairFace21 N J q
      ⟨nativeHochShapeAppend31 (.cons (z:=z) p v) g.target,
        nativeHochTupleAppend31 (L:=N) (.cons (z:=z) p v) g.target w
          (nativeKellerSidePairTuples21 N J q t)⟩
    change _=pack (d+nativeHochDeg31 (.cons (z:=z) p v))
    have h : _=pack ((d+(p-1))+nativeHochDeg31 v) :=
      congrArg prepend (ih w.2 (d+(p-1)))
    have hd : (d+(p-1))+nativeHochDeg31 v=d+nativeHochDeg31 (.cons (z:=z) p v) := by
      change (d+(p-1))+nativeHochDeg31 v=d+(p-1+nativeHochDeg31 v)
      exact add_assoc d (p-1) (nativeHochDeg31 v)
    exact h.trans (congrArg pack hd)

theorem nativeKellerSidePairUnderPrefix_tensor21 {x a y : S}
    (v : NativeHochShape31 S a y) {s : NativeHochShape31 S x a}
    (J : NativeKellerSidePairSite21 s) (t : nativeHochTuple31 N s) (w : nativeHochTuple31 N v) (d : ℤ) :
    let W := nativeHochShapeAppend31 v s
    let A := nativeKellerSidePairUnderPrefix21 v J
    let f := nativeKellerSidePairFace21 N A d
    let g := nativeKellerSidePairFace21 N J (d+nativeHochDeg31 v)
    (⟨f.target,f.linear (nativeHochPureTensor31 (L:=N) W (nativeHochTupleAppend31 (L:=N) v s w t))⟩ :
      Σ Q : NativeHochShape31 S x y, (nativeHochTensor31 N Q : Type (max u v))) =
    ⟨nativeHochShapeAppend31 v g.target,
      nativeHochPureTensor31 (L:=N) (nativeHochShapeAppend31 v g.target)
        (nativeHochTupleAppend31 (L:=N) v g.target w
          (nativeKellerSidePairTuples21 N J (d+nativeHochDeg31 v) t))⟩ := by
  intro W A f g
  let wt := nativeHochTupleAppend31 (L:=N) v s w t
  let tens : (Σ Q : NativeHochShape31 S x y, nativeHochTuple31 N Q) →
      (Σ Q : NativeHochShape31 S x y, (nativeHochTensor31 N Q : Type (max u v))) :=
    fun u => ⟨u.1,nativeHochPureTensor31 (L:=N) u.1 u.2⟩
  let pack (u : nativeHochTensor31 N f.target) :
      Σ Q : NativeHochShape31 S x y, (nativeHochTensor31 N Q : Type (max u v)) := ⟨f.target,u⟩
  exact (congrArg pack (nativeKellerSidePairFace_pure21 N A d wt)).trans
    (congrArg tens (nativeKellerSidePairUnderPrefix_tuple21 N v J t w d))

#print axioms nativeKellerSidePairUnderPrefix_tuple21
#print axioms nativeKellerSidePairUnderPrefix_tensor21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
