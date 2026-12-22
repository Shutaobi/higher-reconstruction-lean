import HigherReconstruction.DiagonalKellerNativeHochBarSideFace21
import HigherReconstruction.DiagonalKellerNativeHochBarInternalMerge21
import HigherReconstruction.DiagonalKellerNativeGraphMixedArity21

/-! Enumerate the consecutive pure pairs of the exact side word,
not the set of their target shapes. At a cons, the leading pair is
present iff the tail has a leading letter; the remaining pairs lie
in the tail after crossing the first suspended degree. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}

def nativeKellerBarSideMergeHead21 (N : Table.{u,max u v,w} k S) {x a₀ a₁ a₂ : S}
    (s : NativeHochShape31 S x a₀) (d p j : ℤ) :
    NativeKellerBarSideFace21 N (.cons (z:=a₂) p (.cons (z:=a₁) j s)) where
  target := .cons (z:=a₂) (p+j) s
  rises := by
    change p+j-1+nativeHochDeg31 s=(p-1+(j-1+nativeHochDeg31 s))+1
    omega
  linear :=
    (TensorProduct.map (nativeKellerBarSlotMerge21 N (a₀:=a₀) (a₁:=a₁) (a₂:=a₂) d p j) LinearMap.id).comp
      (TensorProduct.assoc k ((N.hom a₁ a₂).X p) ((N.hom a₀ a₁).X j) (nativeHochTensor31 N s)).symm.toLinearMap

def nativeKellerBarSideLeadingPair21 (N : Table.{u,max u v,w} k S) {x y z : S}
    (s : NativeHochShape31 S x y) (d p : ℤ) :
    List (NativeKellerBarSideFace21 N (.cons (z:=z) p s)) :=
  NativeHochShape31.rec
    (motive:=fun _ t => List (NativeKellerBarSideFace21 N (.cons (z:=z) p t)))
    []
    (fun {a₀ a₁} j t _ => [nativeKellerBarSideMergeHead21 N (a₁:=a₁) (a₂:=z) t d p j]) s

def nativeKellerBarSideMergeFaces21 (N : Table.{u,max u v,w} k S) {x y : S}
    (s : NativeHochShape31 S x y) : ℤ → List (NativeKellerBarSideFace21 N s) :=
  NativeHochShape31.rec
    (motive:=fun _ t => ℤ → List (NativeKellerBarSideFace21 N t))
    (fun _ => [])
    (fun {y z} p t ih d =>
      nativeKellerBarSideLeadingPair21 N (z:=z) t d p ++
        (ih (d+(p-1))).map (nativeKellerBarSideFacePrepend21 N (z:=z) p)) s

theorem nativeKellerBarSideMergeFaces_cons21 (N : Table.{u,max u v,w} k S) {x y z : S}
    (s : NativeHochShape31 S x y) (d p : ℤ) :
    nativeKellerBarSideMergeFaces21 N (.cons (z:=z) p s) d =
      nativeKellerBarSideLeadingPair21 N (z:=z) s d p ++
        (nativeKellerBarSideMergeFaces21 N s (d+(p-1))).map (nativeKellerBarSideFacePrepend21 N (z:=z) p) :=
  rfl

theorem nativeKellerBarSideLeadingPair_count21 (N : Table.{u,max u v,w} k S) {x y z : S}
    (s : NativeHochShape31 S x y) (d p : ℤ) :
    (nativeKellerBarSideLeadingPair21 N (z:=z) s d p).length =
      if nativeHochLength31 s=0 then 0 else 1 := by
  cases s with
  | nil => rfl
  | cons j s =>
    change 1 = (if nativeHochLength31 s+1=0 then 0 else 1)
    rw [if_neg (show ¬nativeHochLength31 s+1=0 by omega)]

theorem nativeKellerBarSideMergeFaces_count21 (N : Table.{u,max u v,w} k S) {x y : S}
    (s : NativeHochShape31 S x y) : ∀ d : ℤ,
      (nativeKellerBarSideMergeFaces21 N s d).length = nativeHochLength31 s-1 := by
  induction s with
  | nil =>
    intro d
    rfl
  | @cons y z p s ih =>
    intro d
    change (nativeKellerBarSideMergeFaces21 N (.cons (z:=z) p s) d).length = nativeHochLength31 s+1-1
    rw [nativeKellerBarSideMergeFaces_cons21,List.length_append,List.length_map,ih,
      nativeKellerBarSideLeadingPair_count21]
    by_cases e : nativeHochLength31 s=0
    · rw [if_pos e,e]
    · rw [if_neg e]
      omega

theorem nativeKellerBarSideMergeHead_pure21 (N : Table.{u,max u v,w} k S) {x a₀ a₁ a₂ : S}
    (s : NativeHochShape31 S x a₀) (d : ℤ) {p j : ℤ}
    (a : (N.hom a₁ a₂).X p) (b : (N.hom a₀ a₁).X j) (c : nativeHochTuple31 N s) :
    (nativeKellerBarSideMergeHead21 N (a₁:=a₁) (a₂:=a₂) s d p j).linear
      (nativeHochPureTensor31 (L:=N) (.cons (z:=a₂) p (.cons (z:=a₁) j s)) (a,(b,c))) =
    twist (d+(p-1)) (N.m (rfl : p+j=p+j) a b) ⊗ₜ[k] nativeHochPureTensor31 (L:=N) s c := by
  change ((TensorProduct.map (nativeKellerBarSlotMerge21 N (a₀:=a₀) (a₁:=a₁) (a₂:=a₂) d p j) LinearMap.id).comp
        (TensorProduct.assoc k ((N.hom a₁ a₂).X p) ((N.hom a₀ a₁).X j) (nativeHochTensor31 N s)).symm.toLinearMap)
      (a ⊗ₜ[k] (b ⊗ₜ[k] nativeHochPureTensor31 (L:=N) s c)) =
    twist (d+(p-1)) (N.m (rfl : p+j=p+j) a b) ⊗ₜ[k] nativeHochPureTensor31 (L:=N) s c
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul,nativeKellerBarSlotMerge_tmul21,LinearMap.id_apply]

#print axioms nativeKellerBarSideMergeFaces_cons21
#print axioms nativeKellerBarSideLeadingPair_count21
#print axioms nativeKellerBarSideMergeFaces_count21
#print axioms nativeKellerBarSideMergeHead_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
