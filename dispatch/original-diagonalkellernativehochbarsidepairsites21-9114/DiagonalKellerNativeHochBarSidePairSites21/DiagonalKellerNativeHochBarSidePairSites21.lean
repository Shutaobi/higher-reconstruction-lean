import HigherReconstruction.DiagonalKellerNativeHochBarSideMergeFaces21

/-! Adjacent-pair occurrences in the original homogeneous side shape.
The witness supplies exactly the existing typed face and its signed
pure tensor read; no tensor is treated as a basis word. The ordered
projection is literally the already defined list of pure merges. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}

inductive NativeKellerSidePairSite21 {x : S} : {y : S} → NativeHochShape31 S x y → Type w where
  | head {a₀ a₁ a₂ : S} (s : NativeHochShape31 S x a₀) (p j : ℤ) :
      NativeKellerSidePairSite21 (.cons (z:=a₂) p (.cons (z:=a₁) j s))
  | tail {y z : S} {s : NativeHochShape31 S x y} (p : ℤ) (J : NativeKellerSidePairSite21 s) :
      NativeKellerSidePairSite21 (.cons (z:=z) p s)

def nativeKellerSidePairFace21 (N : Table.{u,max u v,w} k S) {x y : S} {s : NativeHochShape31 S x y}
    (J : NativeKellerSidePairSite21 s) (d : ℤ) : NativeKellerBarSideFace21 N s :=
  match J with
  | .head w p j => nativeKellerBarSideMergeHead21 N w d p j
  | .tail p J => nativeKellerBarSideFacePrepend21 N p (nativeKellerSidePairFace21 N J (d+(p-1)))

def nativeKellerSidePairTuples21 (N : Table.{u,max u v,w} k S) {x y : S} {s : NativeHochShape31 S x y}
    (J : NativeKellerSidePairSite21 s) (d : ℤ) :
    nativeHochTuple31 N s → nativeHochTuple31 N (nativeKellerSidePairFace21 N J d).target :=
  match J with
  | .head _ p j => fun t => (twist (d+(p-1)) (N.m (rfl : p+j=p+j) t.1 t.2.1),t.2.2)
  | .tail p J => fun t => (t.1,nativeKellerSidePairTuples21 N J (d+(p-1)) t.2)

theorem nativeKellerSidePairFace_pure21 (N : Table.{u,max u v,w} k S)
    {x y : S} {s : NativeHochShape31 S x y} (J : NativeKellerSidePairSite21 s) :
    ∀ (d : ℤ) (t : nativeHochTuple31 N s),
      (nativeKellerSidePairFace21 N J d).linear (nativeHochPureTensor31 (L:=N) s t) =
        nativeHochPureTensor31 (L:=N) (nativeKellerSidePairFace21 N J d).target (nativeKellerSidePairTuples21 N J d t) := by
  induction J with
  | head s p j =>
    intro d t
    exact nativeKellerBarSideMergeHead_pure21 N s d t.1 t.2.1 t.2.2
  | @tail y z s p J ih =>
    intro d t
    exact (nativeKellerBarSideFacePrepend_pure21 N (nativeKellerSidePairFace21 N J (d+(p-1))) t.1 t.2).trans
      (congrArg (fun Y : nativeHochTensor31 N (nativeKellerSidePairFace21 N J (d+(p-1))).target =>
        (show (N.hom y z).X p from t.1) ⊗ₜ[k] Y) (ih (d+(p-1)) t.2))

private def nativeKellerSideLeadingPairSites21 {x y z : S} (s : NativeHochShape31 S x y) (p : ℤ) :
    List (NativeKellerSidePairSite21 (.cons (z:=z) p s)) :=
  NativeHochShape31.rec
    (motive:=fun _ t => List (NativeKellerSidePairSite21 (.cons (z:=z) p t)))
    []
    (fun {_ a₁} j t _ => [NativeKellerSidePairSite21.head (a₁:=a₁) (a₂:=z) t p j]) s

def nativeKellerSidePairSites21 {x y : S} (s : NativeHochShape31 S x y) :
    List (NativeKellerSidePairSite21 s) :=
  NativeHochShape31.rec (motive:=fun _ t => List (NativeKellerSidePairSite21 t))
    []
    (fun {_ z} p t ih => nativeKellerSideLeadingPairSites21 (z:=z) t p ++
      ih.map (NativeKellerSidePairSite21.tail (z:=z) p)) s

private theorem nativeKellerSideLeadingPairSites_faces21 (N : Table.{u,max u v,w} k S)
    {x y z : S} (s : NativeHochShape31 S x y) (d p : ℤ) :
    (nativeKellerSideLeadingPairSites21 (z:=z) s p).map (fun J => nativeKellerSidePairFace21 N J d) =
      nativeKellerBarSideLeadingPair21 N (z:=z) s d p := by
  cases s <;> rfl

theorem nativeKellerSidePairSites_faces21 (N : Table.{u,max u v,w} k S)
    {x y : S} (s : NativeHochShape31 S x y) : ∀ d : ℤ,
      (nativeKellerSidePairSites21 s).map (fun J => nativeKellerSidePairFace21 N J d) =
        nativeKellerBarSideMergeFaces21 N s d := by
  induction s with
  | nil =>
    intro d
    rfl
  | @cons y z p s ih =>
    intro d
    change ((nativeKellerSideLeadingPairSites21 (z:=z) s p) ++
      (nativeKellerSidePairSites21 s).map (NativeKellerSidePairSite21.tail (z:=z) p)).map
      (fun J => nativeKellerSidePairFace21 N J d) = _
    rw [List.map_append,nativeKellerSideLeadingPairSites_faces21,nativeKellerBarSideMergeFaces_cons21]
    apply congrArg (nativeKellerBarSideLeadingPair21 N (z:=z) s d p ++ ·)
    have hh := congrArg (List.map (nativeKellerBarSideFacePrepend21 N (z:=z) p)) (ih (d+(p-1)))
    rw [List.map_map] at hh
    rw [List.map_map]
    exact hh

def nativeKellerSidePairAfter21 {x a₀ a₁ a₂ y : S}
    (v : NativeHochShape31 S a₂ y) (s : NativeHochShape31 S x a₀) (p j : ℤ) :
    NativeKellerSidePairSite21
      (nativeHochShapeAppend31 v (.cons (z:=a₂) p (.cons (z:=a₁) j s))) :=
  NativeHochShape31.rec (motive:=fun _ w => NativeKellerSidePairSite21
      (nativeHochShapeAppend31 w (.cons (z:=a₂) p (.cons (z:=a₁) j s))))
    (NativeKellerSidePairSite21.head (a₁:=a₁) (a₂:=a₂) s p j)
    (fun {_ _} g _ ih => NativeKellerSidePairSite21.tail g ih) v

theorem nativeKellerSidePairAfter_mem21 {x a₀ a₁ a₂ y : S}
    (v : NativeHochShape31 S a₂ y) (s : NativeHochShape31 S x a₀) (p j : ℤ) :
    nativeKellerSidePairAfter21 (a₁:=a₁) v s p j ∈ nativeKellerSidePairSites21
      (nativeHochShapeAppend31 v (.cons (z:=a₂) p (.cons (z:=a₁) j s))) := by
  induction v with
  | nil =>
    let J := NativeKellerSidePairSite21.head (a₁:=a₁) (a₂:=a₂) s p j
    change J ∈ [J] ++ _
    exact List.mem_append.mpr (Or.inl (List.Mem.head _))
  | @cons b c d v ih =>
    change NativeKellerSidePairSite21.tail (z:=c) d (nativeKellerSidePairAfter21 (a₁:=a₁) v s p j) ∈
      nativeKellerSideLeadingPairSites21 (z:=c) _ d ++
        (nativeKellerSidePairSites21 _).map (NativeKellerSidePairSite21.tail (z:=c) d)
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

#print axioms nativeKellerSidePairFace_pure21
#print axioms nativeKellerSidePairSites_faces21
#print axioms nativeKellerSidePairAfter_mem21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
