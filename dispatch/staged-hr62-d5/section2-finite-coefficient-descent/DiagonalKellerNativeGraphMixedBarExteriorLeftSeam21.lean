import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftExtra21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedLeftSeamFaces21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOuterModule21

/-! The actual A/P_F seam on a mixed exterior tensor with a nonempty
A prefix. The final A letter is split off by the original last-tensor
equivalence, not by moving the middle factor across the prefix.
The outside A degree j contributes its own Koszul phase. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorMiddleAt21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j r : ℤ)
    (o : (L.hom a₁ a).X j) (x : nativeHochTensor31 L I.aPrefix)
    (y : nativeHochTensor31 M I.bSuffix) (e : (M.hom b b₀).X r) :
    (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b I j r :=
  let O := (L.hom a₁ a).X j
  let A := nativeHochTensor31 L I.aPrefix
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let B := nativeHochTensor31 M I.bSuffix
  let R := (M.hom b b₀).X r
  (TensorProduct.mk k O ((A ⊗[k] (P ⊗[k] B)) ⊗[k] R) o).comp
    (((TensorProduct.mk k (A ⊗[k] (P ⊗[k] B)) R).flip e).comp
      ((TensorProduct.mk k A (P ⊗[k] B) x).comp
        ((TensorProduct.mk k P B).flip y)))

def nativeKellerMixedBarExteriorLeftSeam21 {a₀ a₁ a₂ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p m r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b
      (⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,vB⟩ :
        NativeGraphKellerIndex21 b₀ a₂) j r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (⟨a₁,b₁,vA,p+m,vB⟩ :
        NativeGraphKellerIndex21 b₀ a₂) j r :=
  let O := (L.hom a₂ a).X j
  let B := (M.hom b b₀).X r
  twist j (TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map (nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p m).linear
      (LinearMap.id : B →ₗ[k] B)))

private theorem nativeKellerMixedLastSeam_beta21 {a₀ a₁ a₂ : S} {b₀ b₁ : T} {p m : ℤ}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁)
    (x : nativeHochTuple31 L vA) (g : (L.hom a₀ a₁).X p)
    (z : (M.hom b₁ (F.obj a₀)).X m) (y : nativeHochTensor31 M vB) :
    let W := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let X₀ := nativeHochPureTensor31 (L:=L) W
      (nativeHochTupleAppend31 vA (.cons (z:=a₁) p (.nil a₀)) x (g,PUnit.unit))
    let X := nativeHochPureTensor31 (L:=L) vA x
    let z' := -M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁)
      (rfl : p+m=p+m) (F.push a₀ a₁ p g) z
    (nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p m).linear
        (X₀ ⊗ₜ[k] (z ⊗ₜ[k] y)) =
      X ⊗ₜ[k] (twist (nativeHochDeg31 vA) z' ⊗ₜ[k] y) := by
  intro W X₀ X z'
  let A := nativeHochTensor31 L vA
  let P := (L.hom a₀ a₁).X p
  let B := (M.hom b₁ (F.obj a₀)).X m ⊗[k] nativeHochTensor31 M vB
  let E := nativeHochLastTensorSplit21 L vA a₀ p
  let E' := TensorProduct.assoc k A P B
  let eB : B →ₗ[k] B := LinearMap.id
  let H := nativeKellerMixedLeftTensorAction21 F (a₀:=a₀) vA vB p m
  have hE : E X₀=X ⊗ₜ[k] g := nativeHochLastTensorSplit_pure21 L vA x g
  have hA : (TensorProduct.map E.toLinearMap eB) (X₀ ⊗ₜ[k] (z ⊗ₜ[k] y)) =
      (X ⊗ₜ[k] g) ⊗ₜ[k] (z ⊗ₜ[k] y) :=
    (TensorProduct.map_tmul E.toLinearMap eB X₀ (z ⊗ₜ[k] y)).trans
      (congrArg (fun T₀ : A ⊗[k] P => T₀ ⊗ₜ[k] (z ⊗ₜ[k] y)) hE)
  calc
    _ = H (E' ((TensorProduct.map E.toLinearMap eB) (X₀ ⊗ₜ[k] (z ⊗ₜ[k] y)))) := rfl
    _ = H (E' ((X ⊗ₜ[k] g) ⊗ₜ[k] (z ⊗ₜ[k] y))) := congrArg (fun t => H (E' t)) hA
    _ = H (X ⊗ₜ[k] (g ⊗ₜ[k] (z ⊗ₜ[k] y))) := congrArg H (TensorProduct.assoc_tmul X g (z ⊗ₜ[k] y))
    _ = _ := nativeKellerMixedLeftTensorAction_tmul21 F vA vB X g z y

private theorem nativeKellerMixedBarLeftSeamTwist_apply21 {U V : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (d : ℤ) (g : U →ₗ[k] V) (x : U) : (twist d g) x = twist d (g x) := by
  by_cases e : d%2=0
  · simp only [twist,if_pos e]
  · simp only [twist,if_neg e,LinearMap.neg_apply]

theorem nativeKellerMixedBarExteriorLeftSeam_pure21 {a₀ a₁ a₂ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p m r : ℤ)
    (o : (L.hom a₂ a).X j) (x : nativeHochTuple31 L vA) (g : (L.hom a₀ a₁).X p)
    (z : (M.hom b₁ (F.obj a₀)).X m) (y : nativeHochTensor31 M vB) (e : (M.hom b b₀).X r) :
    let W := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let X₀ := nativeHochPureTensor31 (L:=L) W
      (nativeHochTupleAppend31 vA (.cons (z:=a₁) p (.nil a₀)) x (g,PUnit.unit))
    let X := nativeHochPureTensor31 (L:=L) vA x
    let J : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₁,b₁,vA,p+m,vB⟩
    let z' := -M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁)
      (rfl : p+m=p+m) (F.push a₀ a₁ p g) z
    nativeKellerMixedBarExteriorLeftSeam21 F a b (a₀:=a₀) vA vB j p m r
        (o ⊗ₜ[k] ((X₀ ⊗ₜ[k] (z ⊗ₜ[k] y)) ⊗ₜ[k] e)) =
      nativeKellerMixedBarExteriorMiddleAt21 F a b J j r o X y e
        (twist (j+nativeHochDeg31 vA) z') := by
  intro W X₀ X J z'
  let d := (nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p m).linear
  let idO : (L.hom a₂ a).X j →ₗ[k] (L.hom a₂ a).X j := LinearMap.id
  let idB : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r := LinearMap.id
  let tail := TensorProduct.map d idB
  let raw := TensorProduct.map idO tail
  let b₀in := X₀ ⊗ₜ[k] (z ⊗ₜ[k] y)
  let input := o ⊗ₜ[k] (b₀in ⊗ₜ[k] e)
  let pack := nativeKellerMixedBarExteriorMiddleAt21 F a b J j r o X y e
  have q : d b₀in = X ⊗ₜ[k] (twist (nativeHochDeg31 vA) z' ⊗ₜ[k] y) :=
    nativeKellerMixedLastSeam_beta21 F vA vB x g z y
  have htail : tail (b₀in ⊗ₜ[k] e) =
      (X ⊗ₜ[k] (twist (nativeHochDeg31 vA) z' ⊗ₜ[k] y)) ⊗ₜ[k] e :=
    (TensorProduct.map_tmul d idB b₀in e).trans (congrArg (fun t => t ⊗ₜ[k] e) q)
  have hraw : raw input = pack (twist (nativeHochDeg31 vA) z') :=
    (TensorProduct.map_tmul idO tail o (b₀in ⊗ₜ[k] e)).trans
      (congrArg (fun t => o ⊗ₜ[k] t) htail)
  change (twist j raw) input = pack (twist (j+nativeHochDeg31 vA) z')
  calc
    _ = twist j (raw input) := nativeKellerMixedBarLeftSeamTwist_apply21 j raw input
    _ = twist j (pack (twist (nativeHochDeg31 vA) z')) := congrArg (twist j) hraw
    _ = pack (twist j (twist (nativeHochDeg31 vA) z')) :=
      (twist_map pack j (twist (nativeHochDeg31 vA) z')).symm
    _ = _ := congrArg pack (DiagonalRight.twist_sum j (nativeHochDeg31 vA) z').symm

#print axioms nativeKellerMixedBarExteriorMiddleAt21
#print axioms nativeKellerMixedBarExteriorLeftSeam21
#print axioms nativeKellerMixedBarExteriorLeftSeam_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
