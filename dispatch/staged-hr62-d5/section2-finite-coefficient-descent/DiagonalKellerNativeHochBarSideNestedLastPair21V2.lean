import HigherReconstruction.DiagonalKellerNativeHochBarSidePairSites21

/-! The last pair on the actual twice-appended native B shape,
without replacing it by a flattened append. The dependent
occurrence is in the original signed merge roster. Its target
and pure tensor retain the same preceding shape and the one
product arrow of degree p+r. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights

universe u v w
variable {k : Type u} [Field k] {S : Type w}

def nativeKellerSideNestedLastPairShape21 {x b₀ b₁ y : S}
    (vB : NativeHochShape31 S b₁ y) (p r : ℤ) : NativeHochShape31 S x y :=
  nativeHochShapeAppend31 (nativeHochShapeAppend31 vB (.cons (z:=b₁) p (.nil b₀)))
    (.cons (z:=b₀) r (.nil x))

def nativeKellerSideNestedLastPairSite21 {x b₀ b₁ y : S}
    (vB : NativeHochShape31 S b₁ y) (p r : ℤ) :
    NativeKellerSidePairSite21 (nativeKellerSideNestedLastPairShape21 (x:=x) (b₀:=b₀) vB p r) :=
  NativeHochShape31.rec (motive:=fun _ t =>
    NativeKellerSidePairSite21 (nativeKellerSideNestedLastPairShape21 (x:=x) (b₀:=b₀) t p r))
    (NativeKellerSidePairSite21.head (a₁:=b₀) (a₂:=b₁) (.nil x) p r)
    (fun {_ _} q _ ih => NativeKellerSidePairSite21.tail q ih) vB

def nativeKellerSideNestedLastPairTuple21 (N : Table.{u,max u v,w} k S) {x b₀ b₁ y : S}
    (vB : NativeHochShape31 S b₁ y) {p r : ℤ}
    (v : nativeHochTuple31 N vB) (g : (N.hom b₀ b₁).X p) (e : (N.hom x b₀).X r) :
    nativeHochTuple31 N (nativeKellerSideNestedLastPairShape21 (x:=x) (b₀:=b₀) vB p r) :=
  nativeHochTupleAppend31 (nativeHochShapeAppend31 vB (.cons (z:=b₁) p (.nil b₀)))
    (.cons (z:=b₀) r (.nil x))
    (nativeHochTupleAppend31 vB (.cons (z:=b₁) p (.nil b₀)) v (g,PUnit.unit)) (e,PUnit.unit)

private theorem nativeKellerSideNestedLastPair_mem21 {x b₀ b₁ y : S}
    (vB : NativeHochShape31 S b₁ y) (p r : ℤ) :
    nativeKellerSideNestedLastPairSite21 (x:=x) (b₀:=b₀) vB p r ∈
      nativeKellerSidePairSites21 (nativeKellerSideNestedLastPairShape21 (x:=x) (b₀:=b₀) vB p r) := by
  induction vB with
  | nil =>
    let J := NativeKellerSidePairSite21.head (a₁:=b₀) (a₂:=b₁) (.nil x) p r
    change J ∈ [J] ++ _
    exact List.mem_append.mpr (Or.inl (List.Mem.head _))
  | @cons y z q vB ih =>
    change NativeKellerSidePairSite21.tail (z:=z) q (nativeKellerSideNestedLastPairSite21 (x:=x) (b₀:=b₀) vB p r) ∈
      _ ++ (nativeKellerSidePairSites21 (nativeKellerSideNestedLastPairShape21 (x:=x) (b₀:=b₀) vB p r)).map
        (NativeKellerSidePairSite21.tail (z:=z) q)
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

theorem nativeKellerSideNestedLastPair_faceMem21 (N : Table.{u,max u v,w} k S) {x b₀ b₁ y : S}
    (vB : NativeHochShape31 S b₁ y) (d p r : ℤ) :
    nativeKellerSidePairFace21 N (nativeKellerSideNestedLastPairSite21 (x:=x) (b₀:=b₀) vB p r) d ∈
      nativeKellerBarSideMergeFaces21 N (nativeKellerSideNestedLastPairShape21 (x:=x) (b₀:=b₀) vB p r) d := by
  rw [← nativeKellerSidePairSites_faces21]
  exact List.mem_map.mpr ⟨_,nativeKellerSideNestedLastPair_mem21 vB p r,rfl⟩

theorem nativeKellerSideNestedLastPair_target21 (N : Table.{u,max u v,w} k S) {x b₀ b₁ y : S}
    (vB : NativeHochShape31 S b₁ y) (p r : ℤ) : ∀ d : ℤ,
    (nativeKellerSidePairFace21 N (nativeKellerSideNestedLastPairSite21 (x:=x) (b₀:=b₀) vB p r) d).target =
      nativeHochShapeAppend31 vB (.cons (z:=b₁) (p+r) (.nil x)) := by
  induction vB with
  | nil =>
    intro d
    rfl
  | @cons y z q vB ih =>
    intro d
    let prepend : NativeHochShape31 S x y → NativeHochShape31 S x z :=
      fun t => NativeHochShape31.cons (z:=z) q t
    change prepend ((nativeKellerSidePairFace21 N
        (nativeKellerSideNestedLastPairSite21 (x:=x) (b₀:=b₀) vB p r) (d+(q-1))).target) =
      prepend (nativeHochShapeAppend31 vB (.cons (z:=b₁) (p+r) (.nil x)))
    exact congrArg prepend (ih (d+(q-1)))

private theorem nativeKellerSideNestedLastPairTuple_read21 (N : Table.{u,max u v,w} k S)
    {x b₀ b₁ y : S} (vB : NativeHochShape31 S b₁ y) {p r : ℤ}
    (g : (N.hom b₀ b₁).X p) (e : (N.hom x b₀).X r) :
    ∀ (v : nativeHochTuple31 N vB) (d : ℤ),
    let J := nativeKellerSideNestedLastPairSite21 (x:=x) (b₀:=b₀) vB p r
    let face := nativeKellerSidePairFace21 N J d
    ⟨face.target,nativeKellerSidePairTuples21 N J d (nativeKellerSideNestedLastPairTuple21 N vB v g e)⟩ =
      (⟨nativeHochShapeAppend31 vB (.cons (z:=b₁) (p+r) (.nil x)),
        nativeHochTupleAppend31 vB (.cons (z:=b₁) (p+r) (.nil x)) v
          (twist (d+nativeHochDeg31 vB+(p-1)) (N.m (rfl : p+r=p+r) g e),PUnit.unit)⟩ :
        Σ W : NativeHochShape31 S x y, nativeHochTuple31 N W) := by
  induction vB with
  | nil =>
    intro v d
    let z := N.m (rfl : p+r=p+r) g e
    let put (e' : (N.hom x b₁).X (p+r)) : Σ W : NativeHochShape31 S x b₁, nativeHochTuple31 N W :=
      ⟨.cons (z:=b₁) (p+r) (.nil x),(e',PUnit.unit)⟩
    change put (twist (d+(p-1)) z)=put (twist (d+0+(p-1)) z)
    exact congrArg (fun i : ℤ => put (twist i z)) (by omega)
  | @cons y z q vB ih =>
    intro v d
    let prepend (t : Σ W : NativeHochShape31 S x y, nativeHochTuple31 N W) :
        Σ W : NativeHochShape31 S x z, nativeHochTuple31 N W := ⟨.cons (z:=z) q t.1,(v.1,t.2)⟩
    let put (i : ℤ) : Σ W : NativeHochShape31 S x z, nativeHochTuple31 N W :=
      prepend ⟨nativeHochShapeAppend31 vB (.cons (z:=b₁) (p+r) (.nil x)),
        nativeHochTupleAppend31 vB (.cons (z:=b₁) (p+r) (.nil x)) v.2
          (twist i (N.m (rfl : p+r=p+r) g e),PUnit.unit)⟩
    have h := congrArg prepend (ih v.2 (d+(q-1)))
    have he : (d+(q-1))+nativeHochDeg31 vB+(p-1) =
        d+nativeHochDeg31 (.cons (z:=z) q vB)+(p-1) := by
      change (d+(q-1))+nativeHochDeg31 vB+(p-1)=d+(q-1+nativeHochDeg31 vB)+(p-1)
      omega
    change _ = put (d+nativeHochDeg31 (.cons (z:=z) q vB)+(p-1))
    exact h.trans (congrArg put he)

theorem nativeKellerSideNestedLastPair_tensor21 (N : Table.{u,max u v,w} k S) {x b₀ b₁ y : S}
    (vB : NativeHochShape31 S b₁ y) {p r : ℤ}
    (v : nativeHochTuple31 N vB) (g : (N.hom b₀ b₁).X p) (e : (N.hom x b₀).X r) (d : ℤ) :
    let W := nativeKellerSideNestedLastPairShape21 (x:=x) (b₀:=b₀) vB p r
    let J := nativeKellerSideNestedLastPairSite21 (x:=x) (b₀:=b₀) vB p r
    let face := nativeKellerSidePairFace21 N J d
    let T := nativeKellerSideNestedLastPairTuple21 N vB v g e
    ⟨face.target,face.linear (nativeHochPureTensor31 (L:=N) W T)⟩ =
      (⟨nativeHochShapeAppend31 vB (.cons (z:=b₁) (p+r) (.nil x)),
        nativeHochPureTensor31 (L:=N) (nativeHochShapeAppend31 vB (.cons (z:=b₁) (p+r) (.nil x)))
          (nativeHochTupleAppend31 vB (.cons (z:=b₁) (p+r) (.nil x)) v
            (twist (d+nativeHochDeg31 vB+(p-1)) (N.m (rfl : p+r=p+r) g e),PUnit.unit))⟩ :
        Σ W : NativeHochShape31 S x y, (nativeHochTensor31 N W : Type (max u v))) := by
  intro W J face T
  let put (z : nativeHochTensor31 N face.target) :
      Σ V : NativeHochShape31 S x y, (nativeHochTensor31 N V : Type (max u v)) := ⟨face.target,z⟩
  let tensor (z : Σ V : NativeHochShape31 S x y, nativeHochTuple31 N V) :
      Σ V : NativeHochShape31 S x y, (nativeHochTensor31 N V : Type (max u v)) :=
    ⟨z.1,nativeHochPureTensor31 (L:=N) z.1 z.2⟩
  exact (congrArg put (nativeKellerSidePairFace_pure21 N J d T)).trans
    (congrArg tensor (nativeKellerSideNestedLastPairTuple_read21 N vB g e v d))

#print axioms nativeKellerSideNestedLastPairSite21
#print axioms nativeKellerSideNestedLastPair_faceMem21
#print axioms nativeKellerSideNestedLastPair_target21
#print axioms nativeKellerSideNestedLastPair_tensor21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
