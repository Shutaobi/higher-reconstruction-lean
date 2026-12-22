import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftExtraTail21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedUnaryFaces21
import HigherReconstruction.DiagonalKellerNativeHochBarSideMergePhase21

/-! The actual pure-A part of the mixed horizontal contraction.
All inherited A-pair terms cancel after the original extra
degeneracy; only the leading pair remains. The input is the
whole exterior A/P_F/B tensor, with unaltered original endpoints.
A linear read into one common target is allowed at each exact
output index. No seam, outer, or B term is inserted into this sum. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorAFace21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ)
    (J : NativeKellerBarSideFace21 L I.aPrefix) :
    NativeKellerMixedBarExteriorCell21 F a b I p r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedInternalFaceFromA21 F I J).target p r :=
  let O := (L.hom a₁ a).X p
  let B := (M.hom b b₀).X r
  TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map (nativeKellerMixedInternalFaceFromA21 F I J).linear (LinearMap.id : B →ₗ[k] B))

theorem nativeKellerMixedBarExteriorAFace_degree21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ)
    (J : NativeKellerBarSideFace21 L I.aPrefix) :
    nativeKellerMixedBarExteriorDegree21 (nativeKellerMixedInternalFaceFromA21 F I J).target p r =
      nativeKellerMixedBarExteriorDegree21 I p r+1 := by
  change p+(((nativeHochDeg31 J.target+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0)+r) =
    p+(((nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0)+r)+1
  rw [J.rises]
  omega

private theorem nativeKellerExteriorTensorMap_negLeft21 {A A' B B' : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A']
    [AddCommGroup B] [Module k B] [AddCommGroup B'] [Module k B']
    (f : A →ₗ[k] A') (g : B →ₗ[k] B') :
    TensorProduct.map (-f) g = -(TensorProduct.map f g) := by
  apply TensorProduct.ext'
  intro x y
  change (TensorProduct.map (-f) g) (x ⊗ₜ[k] y) = -((TensorProduct.map f g) (x ⊗ₜ[k] y))
  calc
    _ = (-f x) ⊗ₜ[k] g y := TensorProduct.map_tmul (-f) g x y
    _ = -(f x ⊗ₜ[k] g y) := map_neg ((TensorProduct.mk k A' B').flip (g y)) (f x)
    _ = _ := congrArg Neg.neg (TensorProduct.map_tmul f g x y).symm

private theorem nativeKellerExteriorTensorMap_negRight21 {A A' B B' : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A']
    [AddCommGroup B] [Module k B] [AddCommGroup B'] [Module k B']
    (f : A →ₗ[k] A') (g : B →ₗ[k] B') :
    TensorProduct.map f (-g) = -(TensorProduct.map f g) := by
  apply TensorProduct.ext'
  intro x y
  change (TensorProduct.map f (-g)) (x ⊗ₜ[k] y) = -((TensorProduct.map f g) (x ⊗ₜ[k] y))
  calc
    _ = f x ⊗ₜ[k] (-g y) := TensorProduct.map_tmul f (-g) x y
    _ = -(f x ⊗ₜ[k] g y) := map_neg (TensorProduct.mk k A' B' (f x)) (g y)
    _ = _ := congrArg Neg.neg (TensorProduct.map_tmul f g x y).symm

private theorem nativeKellerMixedBarExteriorAFace_neg21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ)
    (J : NativeKellerBarSideFace21 L I.aPrefix) :
    nativeKellerMixedBarExteriorAFace21 F a b I p r (nativeKellerBarSideFaceNeg21 L J) =
      -(nativeKellerMixedBarExteriorAFace21 F a b I p r J) := by
  let eO : (L.hom a₁ a).X p →ₗ[k] (L.hom a₁ a).X p := LinearMap.id
  let eB : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r := LinearMap.id
  let W := NativeKellerMixedBarMiddleRight21 F I
  let eW : W →ₗ[k] W := LinearMap.id
  change TensorProduct.map eO (TensorProduct.map (TensorProduct.map (-J.linear) eW) eB) =
    -(TensorProduct.map eO (TensorProduct.map (TensorProduct.map J.linear eW) eB))
  exact (congrArg (fun f => TensorProduct.map eO (TensorProduct.map f eB))
    (nativeKellerExteriorTensorMap_negLeft21 J.linear eW)).trans
    ((congrArg (fun f => TensorProduct.map eO f)
      (nativeKellerExteriorTensorMap_negLeft21 (TensorProduct.map J.linear eW) eB)).trans
        (nativeKellerExteriorTensorMap_negRight21 eO (TensorProduct.map (TensorProduct.map J.linear eW) eB)))

private theorem nativeKellerMixedBarExteriorAInherited_term21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ)
    {V : Type h} [AddCommGroup V] [Module k V]
    (read : ∀ K : NativeGraphKellerIndex21 b₀ a,
      NativeKellerMixedBarExteriorCell21 F a b K 0 r →ₗ[k] V)
    (x : NativeKellerMixedBarExteriorCell21 F a b I p r)
    (J : NativeKellerBarSideFace21 L I.aPrefix) :
    let I' := nativeGraphKellerIndexPrepend21 a p I
    let J' := nativeKellerBarSideFaceNeg21 L (nativeKellerBarSideFacePrepend21 L (z:=a) p J)
    let K := (nativeKellerMixedInternalFaceFromA21 F I J).target
    read (nativeKellerMixedInternalFaceFromA21 F I' J').target
        (nativeKellerMixedBarExteriorAFace21 F a b I' 0 r J'
          (nativeKellerMixedBarExteriorLeftExtra21 F a b I p r x)) =
      -(read (nativeGraphKellerIndexPrepend21 a p K)
        (nativeKellerMixedBarExteriorLeftExtra21 F a b K p r
          (nativeKellerMixedBarExteriorAFace21 F a b I p r J x))) := by
  intro I' J' K
  let P := nativeKellerBarSideFacePrepend21 L (z:=a) p J
  let K' := nativeGraphKellerIndexPrepend21 a p K
  let s := nativeKellerMixedBarExteriorLeftExtra21 F a b I p r
  let s' := nativeKellerMixedBarExteriorLeftExtra21 F a b K p r
  let W := NativeKellerMixedBarMiddleRight21 F I
  let eW : W →ₗ[k] W := LinearMap.id
  let eB : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r := LinearMap.id
  have he : nativeKellerMixedBarExteriorAFace21 F a b I' 0 r P (s x) =
      s' (nativeKellerMixedBarExteriorAFace21 F a b I p r J x) :=
    LinearMap.congr_fun (nativeKellerMixedBarExteriorTailMap_extra21 F a b I K p J.linear eW eB) x
  have hn : nativeKellerMixedBarExteriorAFace21 F a b I' 0 r J' (s x) =
      -(nativeKellerMixedBarExteriorAFace21 F a b I' 0 r P (s x)) :=
    LinearMap.congr_fun (nativeKellerMixedBarExteriorAFace_neg21 F a b I' 0 r P) (s x)
  change read K' (nativeKellerMixedBarExteriorAFace21 F a b I' 0 r J' (s x)) =
    -(read K' (s' (nativeKellerMixedBarExteriorAFace21 F a b I p r J x)))
  exact (congrArg (read K') hn).trans ((map_neg (read K') _).trans
    (congrArg (fun y => -(read K' y)) he))

theorem nativeKellerMixedBarExteriorLeftInheritedAMerge_cancel21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ)
    {V : Type h} [AddCommGroup V] [Module k V]
    (read : ∀ K : NativeGraphKellerIndex21 b₀ a,
      NativeKellerMixedBarExteriorCell21 F a b K 0 r →ₗ[k] V)
    (x : NativeKellerMixedBarExteriorCell21 F a b I p r) :
    let I' := nativeGraphKellerIndexPrepend21 a p I
    let f := fun J : NativeKellerBarSideFace21 L I'.aPrefix =>
      read (nativeKellerMixedInternalFaceFromA21 F I' J).target
        (nativeKellerMixedBarExteriorAFace21 F a b I' 0 r J
          (nativeKellerMixedBarExteriorLeftExtra21 F a b I p r x))
    let g := fun J : NativeKellerBarSideFace21 L I.aPrefix =>
      let K := (nativeKellerMixedInternalFaceFromA21 F I J).target
      read (nativeGraphKellerIndexPrepend21 a p K)
        (nativeKellerMixedBarExteriorLeftExtra21 F a b K p r
          (nativeKellerMixedBarExteriorAFace21 F a b I p r J x))
    ((nativeKellerBarSideMergeFaces21 L I'.aPrefix 0).map f).sum +
        ((nativeKellerBarSideMergeFaces21 L I.aPrefix p).map g).sum =
      ((nativeKellerBarSideLeadingPair21 L (z:=a) I.aPrefix 0 p).map f).sum := by
  intro I' f g
  let step := fun J : NativeKellerBarSideFace21 L I.aPrefix =>
    nativeKellerBarSideFaceNeg21 L (nativeKellerBarSideFacePrepend21 L (z:=a) p J)
  have hterm (J : NativeKellerBarSideFace21 L I.aPrefix) : f (step J) = -g J :=
    nativeKellerMixedBarExteriorAInherited_term21 F a b I p r read x J
  have hsum : ∀ l : List (NativeKellerBarSideFace21 L I.aPrefix),
      (l.map (f ∘ step)).sum = -(l.map g).sum := by
    intro l
    induction l with
    | nil => simp only [List.map_nil,List.sum_nil,neg_zero]
    | cons J l ih =>
      change f (step J)+(l.map (f ∘ step)).sum = -(g J+(l.map g).sum)
      calc
        _ = -g J + -(l.map g).sum := congrArg₂ (· + ·) (hterm J) ih
        _ = -(l.map g).sum + -g J := add_comm _ _
        _ = _ := (neg_add_rev (g J) (l.map g).sum).symm
  have hphase : nativeKellerBarSideMergeFaces21 L I'.aPrefix 0 =
      nativeKellerBarSideLeadingPair21 L (z:=a) I.aPrefix 0 p ++
        (nativeKellerBarSideMergeFaces21 L I.aPrefix p).map step :=
    nativeKellerBarSideMergeFaces_prependExterior21 L (z:=a) I.aPrefix p
  rw [hphase,List.map_append,List.sum_append,List.map_map,hsum,add_assoc,neg_add_cancel,add_zero]

#print axioms nativeKellerMixedBarExteriorAFace21
#print axioms nativeKellerMixedBarExteriorAFace_degree21
#print axioms nativeKellerMixedBarExteriorLeftInheritedAMerge_cancel21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
