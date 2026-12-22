import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftExtraTail21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightSeamFaces21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOuterModule21

/-! The inherited P_F/B seam on the original exterior mixed tensor.
The actual first B letter still acts on the same unsuspended P_F
factor. Its intrinsic middle sign is unchanged. The Koszul phase
crossing the A prefix and the left exterior drops by one under
the checked left extra degeneracy, so these two seam terms cancel. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorRightSeam21 {c a₁ : S} {b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S c a₁) (uB : NativeHochShape31 T b₀ b₁) (j m p r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b
        (⟨c,b₂,v,m,.cons (z:=b₂) p uB⟩ : NativeGraphKellerIndex21 b₀ a₁) j r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b
        (⟨c,b₁,v,m+p,uB⟩ : NativeGraphKellerIndex21 b₀ a₁) j r :=
  let O := (L.hom a₁ a).X j
  let B := (M.hom b b₀).X r
  twist j (TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) v uB m p).linear
      (LinearMap.id : B →ₗ[k] B)))

private def nativeKellerMixedBarRightSeamTail21 {b₀ b₁ b₂ : T}
    (c : S) (uB : NativeHochShape31 T b₀ b₁) (m p : ℤ) :
    ((M.hom b₂ (F.obj c)).X m ⊗[k]
      ((M.hom b₁ b₂).X p ⊗[k] nativeHochTensor31 M uB)) →ₗ[k]
      ((M.hom b₁ (F.obj c)).X (m+p) ⊗[k] nativeHochTensor31 M uB) :=
  (TensorProduct.map (nativeKellerMixedRightAction21 F (a:=c) (b₁:=b₁) (b₂:=b₂) m p)
        (LinearMap.id : nativeHochTensor31 M uB →ₗ[k] nativeHochTensor31 M uB)).comp
    (TensorProduct.assoc k ((M.hom b₂ (F.obj c)).X m) ((M.hom b₁ b₂).X p)
      (nativeHochTensor31 M uB)).symm.toLinearMap

private theorem nativeKellerRightSeam_map_twistLeft21 {U U' V V' : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']
    [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    (d : ℤ) (f : U →ₗ[k] U') (g : V →ₗ[k] V') :
    TensorProduct.map (twist d f) g = twist d (TensorProduct.map f g) := by
  by_cases e : d%2=0
  · simp only [twist,if_pos e]
  · simp only [twist,if_neg e]
    apply TensorProduct.ext'
    intro x y
    change (TensorProduct.map (-f) g) (x ⊗ₜ[k] y) = -((TensorProduct.map f g) (x ⊗ₜ[k] y))
    calc
      _ = (-f x) ⊗ₜ[k] g y := TensorProduct.map_tmul (-f) g x y
      _ = -(f x ⊗ₜ[k] g y) := map_neg ((TensorProduct.mk k U' V').flip (g y)) (f x)
      _ = _ := congrArg Neg.neg (TensorProduct.map_tmul f g x y).symm

private theorem nativeKellerRightSeam_map_twistRight21 {U U' V V' : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']
    [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    (d : ℤ) (f : U →ₗ[k] U') (g : V →ₗ[k] V') :
    TensorProduct.map f (twist d g) = twist d (TensorProduct.map f g) := by
  by_cases e : d%2=0
  · simp only [twist,if_pos e]
  · simp only [twist,if_neg e]
    apply TensorProduct.ext'
    intro x y
    change (TensorProduct.map f (-g)) (x ⊗ₜ[k] y) = -((TensorProduct.map f g) (x ⊗ₜ[k] y))
    calc
      _ = f x ⊗ₜ[k] (-g y) := TensorProduct.map_tmul f (-g) x y
      _ = -(f x ⊗ₜ[k] g y) := map_neg (TensorProduct.mk k U' V' (f x)) (g y)
      _ = _ := congrArg Neg.neg (TensorProduct.map_tmul f g x y).symm

private theorem nativeKellerRightSeam_twist_comp21 {U V W : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (d : ℤ) (f : V →ₗ[k] W) (g : U →ₗ[k] V) :
    (twist d f).comp g = twist d (f.comp g) := by
  apply LinearMap.ext
  intro x
  by_cases e : d%2=0
  · simp only [twist,if_pos e]
  · simp only [twist,if_neg e,LinearMap.comp_apply,LinearMap.neg_apply]

private theorem nativeKellerMixedBarExteriorRightSeam_tail21 {c a₁ : S} {b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S c a₁) (uB : NativeHochShape31 T b₀ b₁) (j m p r : ℤ) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,v,m,.cons (z:=b₂) p uB⟩
    let J : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₁,v,m+p,uB⟩
    nativeKellerMixedBarExteriorRightSeam21 F a b (b₂:=b₂) v uB j m p r =
      twist (j+nativeHochDeg31 v) (nativeKellerMixedBarExteriorTailMap21 F a b I J j
        (LinearMap.id : nativeHochTensor31 L v →ₗ[k] nativeHochTensor31 L v)
        (nativeKellerMixedBarRightSeamTail21 F (b₂:=b₂) c uB m p)
        (LinearMap.id : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r)) := by
  intro I J
  let O := (L.hom a₁ a).X j
  let A := nativeHochTensor31 L v
  let B := (M.hom b b₀).X r
  let U := nativeHochTensor31 M uB
  let eO : O →ₗ[k] O := LinearMap.id
  let eA : A →ₗ[k] A := LinearMap.id
  let eB : B →ₗ[k] B := LinearMap.id
  let eU : U →ₗ[k] U := LinearMap.id
  let act := nativeKellerMixedRightAction21 F (a:=c) (b₁:=b₁) (b₂:=b₂) m p
  let E := (TensorProduct.assoc k ((M.hom b₂ (F.obj c)).X m) ((M.hom b₁ b₂).X p) U).symm.toLinearMap
  change twist j (TensorProduct.map eO (TensorProduct.map
      (TensorProduct.map eA ((TensorProduct.map (twist (nativeHochDeg31 v) act) eU).comp E)) eB)) =
    twist (j+nativeHochDeg31 v) (TensorProduct.map eO (TensorProduct.map
      (TensorProduct.map eA ((TensorProduct.map act eU).comp E)) eB))
  rw [nativeKellerRightSeam_map_twistLeft21,nativeKellerRightSeam_twist_comp21,
    nativeKellerRightSeam_map_twistRight21,nativeKellerRightSeam_map_twistLeft21,
    nativeKellerRightSeam_map_twistRight21]
  exact (DiagonalRight.twist_sum _ _ _).symm

theorem nativeKellerMixedBarExteriorRightSeam_extra21 {c a₁ : S} {b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S c a₁) (uB : NativeHochShape31 T b₀ b₁) (j m p r : ℤ) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,v,m,.cons (z:=b₂) p uB⟩
    let J : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₁,v,m+p,uB⟩
    let I' := nativeGraphKellerIndexPrepend21 a j I
    let J' := nativeGraphKellerIndexPrepend21 a j J
    let s₀ := nativeKellerMixedBarExteriorLeftExtra21 F a b I j r
    let s₁ := nativeKellerMixedBarExteriorLeftExtra21 F a b J j r
    let d₀ : NativeKellerMixedBarExteriorCell21 F a b I j r →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b J j r :=
      nativeKellerMixedBarExteriorRightSeam21 F a b (b₂:=b₂) v uB j m p r
    let d₁ : NativeKellerMixedBarExteriorCell21 F a b I' 0 r →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b J' 0 r :=
      nativeKellerMixedBarExteriorRightSeam21 F a b (b₂:=b₂) (.cons (z:=a) j v) uB 0 m p r
    d₁.comp s₀ = -(s₁.comp d₀) := by
  intro I J I' J' s₀ s₁ d₀ d₁
  let eA : nativeHochTensor31 L v →ₗ[k] nativeHochTensor31 L v := LinearMap.id
  let eO : (L.hom a₁ a).X j →ₗ[k] (L.hom a₁ a).X j := LinearMap.id
  let eB : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r := LinearMap.id
  let G := nativeKellerMixedBarRightSeamTail21 F (b₂:=b₂) c uB m p
  let g₀ := nativeKellerMixedBarExteriorTailMap21 F a b I J j eA G eB
  let g₁ := nativeKellerMixedBarExteriorTailMap21 F a b I' J' 0
    (LinearMap.id : nativeHochTensor31 L (.cons (z:=a) j v) →ₗ[k]
      nativeHochTensor31 L (.cons (z:=a) j v)) G eB
  have he : TensorProduct.map eO eA = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    exact TensorProduct.map_tmul eO eA x y
  have hn := nativeKellerMixedBarExteriorTailMap_signedExtra21 F a b I J j (nativeHochDeg31 v) eA G eB
  rw [show (TensorProduct.map (LinearMap.id : (L.hom a₁ a).X j →ₗ[k] (L.hom a₁ a).X j) eA) =
    LinearMap.id from he] at hn
  have h₀ : d₀ = twist (j+nativeHochDeg31 v) g₀ :=
    nativeKellerMixedBarExteriorRightSeam_tail21 F a b (b₂:=b₂) v uB j m p r
  have h₁ : d₁ = twist (0+nativeHochDeg31 (.cons (z:=a) j v)) g₁ :=
    nativeKellerMixedBarExteriorRightSeam_tail21 F a b (b₂:=b₂) (.cons (z:=a) j v) uB 0 m p r
  have h₁' : d₁ = twist ((j-1)+nativeHochDeg31 v) g₁ :=
    h₁.trans (congrArg (fun q : ℤ => twist q g₁) (zero_add _))
  calc
    _ = (twist ((j-1)+nativeHochDeg31 v) g₁).comp s₀ :=
      congrArg (fun f => f.comp s₀) h₁'
    _ = -(s₁.comp (twist (j+nativeHochDeg31 v) g₀)) := hn
    _ = _ := congrArg (fun f => -(s₁.comp f)) h₀.symm

#print axioms nativeKellerMixedBarExteriorRightSeam21
#print axioms nativeKellerMixedBarExteriorRightSeam_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
