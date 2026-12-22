import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftExtra21
import HigherReconstruction.DiagonalKellerNativeHochBarSideMergeFaces21

/-! The original signed leading A-pair of the actual mixed free
cell after there is a degree-zero A exterior. This lifts the
existing native A-head map, including its suspended sign, without
changing P_F, B, or either exterior tensor slot. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem nativeKellerMixedBarSignedAHead_tmul21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p : ℤ)
    (u : (L.hom a₂ a).X j) (v : (L.hom a₁ a₂).X p)
    (x : nativeHochTensor31 L I.aPrefix) :
    (nativeKellerBarSideMergeHead21 L (a₀:=a₁) (a₁:=a₂) (a₂:=a) I.aPrefix 0 j p).linear
        (u ⊗ₜ[k] (v ⊗ₜ[k] x)) =
      twist (j-1) (L.m (rfl : j+p=j+p) u v) ⊗ₜ[k] x := by
  let X := nativeHochTensor31 L I.aPrefix
  let U := (L.hom a₂ a).X j
  let V := (L.hom a₁ a₂).X p
  let H := (nativeKellerBarSideMergeHead21 L (a₀:=a₁) (a₁:=a₂) (a₂:=a) I.aPrefix 0 j p).linear
  let enter : X →ₗ[k] (U ⊗[k] (V ⊗[k] X)) :=
    (TensorProduct.mk k U (V ⊗[k] X) u).comp (TensorProduct.mk k V X v)
  let exit := TensorProduct.mk k ((L.hom a₁ a).X (j+p)) X (twist (j-1) (L.m (rfl : j+p=j+p) u v))
  have he : H.comp enter=exit := by
    apply nativeHochTensor_ext31 (L:=L) I.aPrefix
    intro c
    change H (u ⊗ₜ[k] (v ⊗ₜ[k] nativeHochPureTensor31 (L:=L) I.aPrefix c)) =
      twist (j-1) (L.m (rfl : j+p=j+p) u v) ⊗ₜ[k] nativeHochPureTensor31 (L:=L) I.aPrefix c
    simpa only [zero_add] using nativeKellerBarSideMergeHead_pure21 L I.aPrefix 0 u v c
  exact LinearMap.congr_fun he x

def nativeKellerMixedBarExteriorLeftHeadMerge21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b
      (nativeGraphKellerIndexPrepend21 a j (nativeGraphKellerIndexPrepend21 a₂ p I)) 0 r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a (j+p) I) 0 r :=
  let H := (nativeKellerBarSideMergeHead21 L (a₀:=a₁) (a₁:=a₂) (a₂:=a) I.aPrefix 0 j p).linear
  let O := (L.hom a a).X 0
  let W := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix
  let B := (M.hom b b₀).X r
  TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map (TensorProduct.map H (LinearMap.id : W →ₗ[k] W)) (LinearMap.id : B →ₗ[k] B))

theorem nativeKellerMixedBarExteriorLeftHeadMerge_pure21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (o : (L.hom a a).X 0) (u : (L.hom a₂ a).X j) (v : (L.hom a₁ a₂).X p)
    (x : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)
    (y : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorLeftHeadMerge21 F a b (a₂:=a₂) I j p r
        (o ⊗ₜ[k] (((u ⊗ₜ[k] (v ⊗ₜ[k] x)) ⊗ₜ[k] z) ⊗ₜ[k] y)) =
      o ⊗ₜ[k] (((twist (j-1) (L.m (rfl : j+p=j+p) u v) ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y) := by
  simp only [nativeKellerMixedBarExteriorLeftHeadMerge21,TensorProduct.map_tmul,LinearMap.id_apply]
  exact congrArg (fun t => o ⊗ₜ[k] ((t ⊗ₜ[k] z) ⊗ₜ[k] y))
    (nativeKellerMixedBarSignedAHead_tmul21 a I j p u v x)

theorem nativeKellerMixedBarExteriorLeftHeadMerge_degree21 {b₀ : T} {a₁ : S}
    (a₂ : S) (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ) :
    nativeKellerMixedBarExteriorDegree21 (nativeGraphKellerIndexPrepend21 a (j+p) I) 0 r =
      nativeKellerMixedBarExteriorDegree21
        (nativeGraphKellerIndexPrepend21 a j (nativeGraphKellerIndexPrepend21 a₂ p I)) 0 r+1 := by
  change 0+(((((j+p)-1+nativeHochDeg31 I.aPrefix)+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0)+r) =
    0+((((j-1+(p-1+nativeHochDeg31 I.aPrefix))+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0)+r)+1
  omega

#print axioms nativeKellerMixedBarExteriorLeftHeadMerge21
#print axioms nativeKellerMixedBarExteriorLeftHeadMerge_pure21
#print axioms nativeKellerMixedBarExteriorLeftHeadMerge_degree21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
