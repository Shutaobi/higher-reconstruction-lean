import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftExtra21

/-! The first raw A-exterior horizontal face on every original
nonempty left prefix. Exactly the outside A-arrow and its adjacent
head compose, with the given homogeneous degree witness. The
original middle graph slot and B-side tensor are not moved. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private def nativeKellerMixedBarLeftOuterLM21
    {U V A W B O : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup A] [Module k A] [AddCommGroup W] [Module k W]
    [AddCommGroup B] [Module k B] [AddCommGroup O] [Module k O]
    (m : U →ₗ[k] V →ₗ[k] O) : (U ⊗[k] (((V ⊗[k] A) ⊗[k] W) ⊗[k] B)) →ₗ[k]
      (O ⊗[k] ((A ⊗[k] W) ⊗[k] B)) :=
  let R := (A ⊗[k] W) ⊗[k] B
  let tail := (TensorProduct.assoc k V (A ⊗[k] W) B).toLinearMap.comp
    (TensorProduct.map (TensorProduct.assoc k V A W).toLinearMap (LinearMap.id : B →ₗ[k] B))
  (TensorProduct.map (TensorProduct.lift m) (LinearMap.id : R →ₗ[k] R)).comp
    ((TensorProduct.assoc k U V R).symm.toLinearMap.comp
      (TensorProduct.map (LinearMap.id : U →ₗ[k] U) tail))

private theorem nativeKellerMixedBarLeftOuterLM_pure21
    {U V A W B O : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup A] [Module k A] [AddCommGroup W] [Module k W]
    [AddCommGroup B] [Module k B] [AddCommGroup O] [Module k O]
    (m : U →ₗ[k] V →ₗ[k] O) (u : U) (v : V) (x : A) (z : W) (y : B) :
    nativeKellerMixedBarLeftOuterLM21 m (u ⊗ₜ[k] (((v ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y)) =
      m u v ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y) := by
  let R := (A ⊗[k] W) ⊗[k] B
  let tail := (TensorProduct.assoc k V (A ⊗[k] W) B).toLinearMap.comp
    (TensorProduct.map (TensorProduct.assoc k V A W).toLinearMap (LinearMap.id : B →ₗ[k] B))
  have htail : tail (((v ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y) =
      v ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y) := by
    change (TensorProduct.assoc k V (A ⊗[k] W) B)
      (TensorProduct.map (TensorProduct.assoc k V A W).toLinearMap (LinearMap.id : B →ₗ[k] B)
        (((v ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y)) = _
    rw [TensorProduct.map_tmul,LinearMap.id_apply]
    change (TensorProduct.assoc k V (A ⊗[k] W) B)
      ((TensorProduct.assoc k V A W ((v ⊗ₜ[k] x) ⊗ₜ[k] z)) ⊗ₜ[k] y) = _
    rw [TensorProduct.assoc_tmul,TensorProduct.assoc_tmul]
  change (TensorProduct.map (TensorProduct.lift m) (LinearMap.id : R →ₗ[k] R))
    ((TensorProduct.assoc k U V R).symm
      (TensorProduct.map (LinearMap.id : U →ₗ[k] U) tail (u ⊗ₜ[k] (((v ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y)))) = _
  rw [TensorProduct.map_tmul,LinearMap.id_apply,htail,TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul,TensorProduct.lift.tmul,LinearMap.id_apply]

def nativeKellerMixedBarExteriorLeftOuter21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) {j p s : ℤ} (r : ℤ) (e : j+p=s) :
    NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a₂ p I) j r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b I s r :=
  nativeKellerMixedBarLeftOuterLM21 (A:=nativeHochTensor31 L I.aPrefix)
    (W:=(M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)
    (B:=(M.hom b b₀).X r) (L.m (a:=a₁) (b:=a₂) (c:=a) e)

theorem nativeKellerMixedBarExteriorLeftOuter_pure21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) {j p s : ℤ} (r : ℤ) (e : j+p=s)
    (u : (L.hom a₂ a).X j) (v : (L.hom a₁ a₂).X p)
    (x : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)
    (y : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r e
      (u ⊗ₜ[k] (((v ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y)) =
      L.m (a:=a₁) (b:=a₂) (c:=a) e u v ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y) :=
  nativeKellerMixedBarLeftOuterLM_pure21 (L.m (a:=a₁) (b:=a₂) (c:=a) e) u v x z y

theorem nativeKellerMixedBarExteriorLeftOuter_degree21 {b₀ : T} {a₁ : S}
    (a₂ : S) (I : NativeGraphKellerIndex21 b₀ a₁) {j p s : ℤ} (r : ℤ) (e : j+p=s) :
    nativeKellerMixedBarExteriorDegree21 I s r =
      nativeKellerMixedBarExteriorDegree21 (nativeGraphKellerIndexPrepend21 a₂ p I) j r+1 := by
  change s+(((nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0)+r) =
    j+((((p-1+nativeHochDeg31 I.aPrefix)+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0)+r)+1
  omega

#print axioms nativeKellerMixedBarExteriorLeftOuter21
#print axioms nativeKellerMixedBarExteriorLeftOuter_pure21
#print axioms nativeKellerMixedBarExteriorLeftOuter_degree21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
