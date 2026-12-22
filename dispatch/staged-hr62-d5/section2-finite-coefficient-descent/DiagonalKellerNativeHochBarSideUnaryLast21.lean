import HigherReconstruction.DiagonalKellerNativeHochBarSideUnaryFaces21

/-! The new final unary site after appending the original right exterior.
The site comes from the actual signed side list. Its degree is shifted on
the same letter; the original prefix and the nil scalar are unchanged. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}

def nativeKellerSideUnaryLast21 (N : Table.{u,max u v,w} k S) {b y : S}
    (s : NativeHochShape31 S b y) (x : S) (r : ℤ) :
    ℤ → NativeKellerBarSideFace21 N (nativeHochShapeAppend31 s (.cons (z:=b) r (.nil x))) :=
  NativeHochShape31.rec (motive:=fun _ t =>
    ℤ → NativeKellerBarSideFace21 N (nativeHochShapeAppend31 t (.cons (z:=b) r (.nil x))))
    (fun d => nativeKellerBarSideUnaryHead21 N (z:=b) (.nil x) d r)
    (fun {_ z} p _ ih d => nativeKellerBarSideFacePrepend21 N (z:=z) p (ih (d+(p-1)))) s

theorem nativeKellerSideUnaryLast_mem21 (N : Table.{u,max u v,w} k S) {b y : S}
    (s : NativeHochShape31 S b y) (x : S) (r : ℤ) : ∀ d : ℤ,
    nativeKellerSideUnaryLast21 N s x r d ∈
      nativeKellerBarSideUnaryFaces21 N (nativeHochShapeAppend31 s (.cons (z:=b) r (.nil x))) d := by
  induction s with
  | nil =>
    intro d
    let J := nativeKellerBarSideUnaryHead21 N (z:=b) (.nil x) d r
    change J ∈ J :: _
    exact List.Mem.head _
  | @cons y z p s ih =>
    intro d
    change nativeKellerBarSideFacePrepend21 N (z:=z) p
      (nativeKellerSideUnaryLast21 N s x r (d+(p-1))) ∈
      nativeKellerBarSideUnaryFaces21 N
        (.cons (z:=z) p (nativeHochShapeAppend31 s (.cons (z:=b) r (.nil x)))) d
    rw [nativeKellerBarSideUnaryFaces_cons21]
    exact List.Mem.tail _ (List.mem_map.mpr ⟨_,ih (d+(p-1)),rfl⟩)

theorem nativeKellerSideUnaryLast_target21 (N : Table.{u,max u v,w} k S) {b y : S}
    (s : NativeHochShape31 S b y) (x : S) (r : ℤ) : ∀ d : ℤ,
    (nativeKellerSideUnaryLast21 N s x r d).target =
      nativeHochShapeAppend31 s (.cons (z:=b) (r+1) (.nil x)) := by
  induction s with
  | nil =>
    intro d
    rfl
  | @cons y z p s ih =>
    intro d
    let prepend : NativeHochShape31 S x y → NativeHochShape31 S x z :=
      fun t => NativeHochShape31.cons (z:=z) p t
    change prepend (nativeKellerSideUnaryLast21 N s x r (d+(p-1))).target =
      prepend (nativeHochShapeAppend31 s (.cons (z:=b) (r+1) (.nil x)))
    exact congrArg prepend (ih (d+(p-1)))

theorem nativeKellerSideUnaryLast_tensor21 (N : Table.{u,max u v,w} k S) {b y x : S}
    (s : NativeHochShape31 S b y) {r : ℤ} (e : (N.hom x b).X r) :
    ∀ (v : nativeHochTuple31 N s) (d : ℤ),
    let W := nativeHochShapeAppend31 s (.cons (z:=b) r (.nil x))
    let W' := nativeHochShapeAppend31 s (.cons (z:=b) (r+1) (.nil x))
    let J := nativeKellerSideUnaryLast21 N s x r d
    let q := nativeHochPureTensor31 (L:=N) W
      (nativeHochTupleAppend31 s (.cons (z:=b) r (.nil x)) v (e,PUnit.unit))
    ⟨J.target,J.linear q⟩ =
      (⟨W',nativeHochPureTensor31 (L:=N) W'
        (nativeHochTupleAppend31 s (.cons (z:=b) (r+1) (.nil x)) v
          (-twist (d+nativeHochDeg31 s) ((N.hom x b).d r e),PUnit.unit))⟩ :
        Σ U : NativeHochShape31 S x y, (nativeHochTensor31 N U : Type (max u v))) := by
  induction s with
  | nil =>
    intro v d
    let put (t : nativeHochTensor31 N (.cons (z:=b) (r+1) (.nil x))) :
        Σ U : NativeHochShape31 S x b, (nativeHochTensor31 N U : Type (max u v)) :=
      ⟨.cons (z:=b) (r+1) (.nil x),t⟩
    change put ((nativeKellerBarSideUnaryHead21 N (z:=b) (.nil x) d r).linear
        (nativeHochPureTensor31 (L:=N) (.cons (z:=b) r (.nil x)) (e,PUnit.unit))) =
      put ((-twist (d+0) ((N.hom x b).d r e)) ⊗ₜ[k] nativeHochPureTensor31 (L:=N) (.nil x) PUnit.unit)
    rw [add_zero]
    exact congrArg put (nativeKellerBarSideUnaryHead_pure21 N (.nil x) d e PUnit.unit)
  | @cons y z p s ih =>
    intro v d
    let W := nativeHochShapeAppend31 s (.cons (z:=b) r (.nil x))
    let W' := nativeHochShapeAppend31 s (.cons (z:=b) (r+1) (.nil x))
    let J := nativeKellerSideUnaryLast21 N s x r (d+(p-1))
    let q := nativeHochTupleAppend31 s (.cons (z:=b) r (.nil x)) v.2 (e,PUnit.unit)
    let prepend (Q : Σ U : NativeHochShape31 S x y, (nativeHochTensor31 N U : Type (max u v))) :
        Σ U : NativeHochShape31 S x z, (nativeHochTensor31 N U : Type (max u v)) :=
      ⟨.cons (z:=z) p Q.1,(show (N.hom y z).X p from v.1) ⊗ₜ[k] Q.2⟩
    let put (i : ℤ) :=
      prepend ⟨W',nativeHochPureTensor31 (L:=N) W'
        (nativeHochTupleAppend31 s (.cons (z:=b) (r+1) (.nil x)) v.2
          (-twist i ((N.hom x b).d r e),PUnit.unit))⟩
    have h₀ : (⟨(nativeKellerBarSideFacePrepend21 N (z:=z) p J).target,
          (nativeKellerBarSideFacePrepend21 N (z:=z) p J).linear
            (nativeHochPureTensor31 (L:=N) (.cons (z:=z) p W) (v.1,q))⟩ :
          Σ U : NativeHochShape31 S x z, (nativeHochTensor31 N U : Type (max u v))) =
        prepend ⟨J.target,J.linear (nativeHochPureTensor31 (L:=N) W q)⟩ :=
      congrArg (fun t : nativeHochTensor31 N (.cons (z:=z) p J.target) =>
        (⟨.cons (z:=z) p J.target,t⟩ :
          Σ U : NativeHochShape31 S x z, (nativeHochTensor31 N U : Type (max u v))))
        (nativeKellerBarSideFacePrepend_pure21 N J v.1 q)
    have hphase : d+(p-1)+nativeHochDeg31 s = d+nativeHochDeg31 (.cons (z:=z) p s) := by
      change d+(p-1)+nativeHochDeg31 s=d+(p-1+nativeHochDeg31 s)
      omega
    change _ = put (d+nativeHochDeg31 (.cons (z:=z) p s))
    exact h₀.trans ((congrArg prepend (ih v.2 (d+(p-1)))).trans (congrArg put hphase))

#print axioms nativeKellerSideUnaryLast21
#print axioms nativeKellerSideUnaryLast_mem21
#print axioms nativeKellerSideUnaryLast_target21
#print axioms nativeKellerSideUnaryLast_tensor21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
