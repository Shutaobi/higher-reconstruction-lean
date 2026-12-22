import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftExtra21
import HigherReconstruction.DiagonalKellerNativeHochLastTensorSplit21

/-! True right augmentation when the old B word is empty. It retains
the actual A prefix and exterior A arrow. The right lifted nil
scalar is removed by the original singleton tensor unitor, then
the old B exterior acts on the right of the same P_F element.
The right section reattaches the two literal right units. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

abbrev NativeKellerMixedBarExteriorRightReduced21 {c a₁ : S}
    (vA : NativeHochShape31 S c a₁) (j n : ℤ) :=
  (L.hom a₁ a).X j ⊗[k] (nativeHochTensor31 L vA ⊗[k] (M.hom b (F.obj c)).X n)

def nativeKellerMixedBarExteriorRightNilAug21 {c a₁ : S} {b₁ : T}
    (vA : NativeHochShape31 S c a₁) (j : ℤ) {m r n : ℤ} (h : m+r=n) :
    NativeKellerMixedBarExteriorCell21 F a b
      (⟨c,b₁,vA,m,.nil b₁⟩ : NativeGraphKellerIndex21 b₁ a₁) j r →ₗ[k]
        NativeKellerMixedBarExteriorRightReduced21 F a b vA j n :=
  let O := (L.hom a₁ a).X j
  let A := nativeHochTensor31 L vA
  let P := (M.hom b₁ (F.obj c)).X m
  let R := (M.hom b b₁).X r
  let idA : A →ₗ[k] A := LinearMap.id
  let strip := nativeHochSingletonTensorEquiv21 M b₁ (F.obj c) m
  let μ := TensorProduct.lift (times F (A:=Sum.inr b) (B:=Sum.inr b₁) (C:=Sum.inl c) h)
  let before := TensorProduct.map (TensorProduct.map idA strip.toLinearMap) (LinearMap.id : R →ₗ[k] R)
  let inner := (TensorProduct.map idA μ).comp ((TensorProduct.assoc k A P R).toLinearMap.comp before)
  TensorProduct.map (LinearMap.id : O →ₗ[k] O) inner

theorem nativeKellerMixedBarExteriorRightNilAug_pure21 {c a₁ : S} {b₁ : T}
    (vA : NativeHochShape31 S c a₁) (j : ℤ) {m r n : ℤ} (h : m+r=n)
    (o : (L.hom a₁ a).X j) (x : nativeHochTensor31 L vA)
    (z : (M.hom b₁ (F.obj c)).X m) (e : (M.hom b b₁).X r) :
    nativeKellerMixedBarExteriorRightNilAug21 F a b vA j h
      (o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) (.nil b₁) PUnit.unit)) ⊗ₜ[k] e)) =
      o ⊗ₜ[k] (x ⊗ₜ[k] times F (A:=Sum.inr b) (B:=Sum.inr b₁) (C:=Sum.inl c) h z e) := by
  let O := (L.hom a₁ a).X j
  let A := nativeHochTensor31 L vA
  let P := (M.hom b₁ (F.obj c)).X m
  let R := (M.hom b b₁).X r
  let idA : A →ₗ[k] A := LinearMap.id
  let idR : R →ₗ[k] R := LinearMap.id
  let strip := nativeHochSingletonTensorEquiv21 M b₁ (F.obj c) m
  let μ := TensorProduct.lift (times F (A:=Sum.inr b) (B:=Sum.inr b₁) (C:=Sum.inl c) h)
  let E := TensorProduct.assoc k A P R
  let mid := TensorProduct.map idA strip.toLinearMap
  let before := TensorProduct.map mid idR
  let finish := TensorProduct.map idA μ
  let inner := finish.comp (E.toLinearMap.comp before)
  let y₀ := nativeHochPureTensor31 (L:=M) (.nil b₁) PUnit.unit
  let t := (x ⊗ₜ[k] (z ⊗ₜ[k] y₀)) ⊗ₜ[k] e
  let z' := times F (A:=Sum.inr b) (B:=Sum.inr b₁) (C:=Sum.inl c) h z e
  have hs : strip (z ⊗ₜ[k] y₀)=z := nativeHochSingletonTensorEquiv_pure21 M z
  have hm : mid (x ⊗ₜ[k] (z ⊗ₜ[k] y₀))=x ⊗ₜ[k] z :=
    (TensorProduct.map_tmul idA strip.toLinearMap x (z ⊗ₜ[k] y₀)).trans
      (congrArg (fun p => x ⊗ₜ[k] p) hs)
  have hb : before t=(x ⊗ₜ[k] z) ⊗ₜ[k] e :=
    (TensorProduct.map_tmul mid idR (x ⊗ₜ[k] (z ⊗ₜ[k] y₀)) e).trans
      (congrArg (fun p => p ⊗ₜ[k] e) hm)
  have hμ : μ (z ⊗ₜ[k] e)=z' := TensorProduct.lift.tmul z e
  have hi : inner t=x ⊗ₜ[k] z' := by
    change finish (E (before t))=_
    calc
      _ = finish (E ((x ⊗ₜ[k] z) ⊗ₜ[k] e)) := congrArg (fun p => finish (E p)) hb
      _ = finish (x ⊗ₜ[k] (z ⊗ₜ[k] e)) := congrArg finish (TensorProduct.assoc_tmul x z e)
      _ = x ⊗ₜ[k] μ (z ⊗ₜ[k] e) := TensorProduct.map_tmul idA μ x (z ⊗ₜ[k] e)
      _ = _ := congrArg (fun p => x ⊗ₜ[k] p) hμ
  exact (TensorProduct.map_tmul (LinearMap.id : O →ₗ[k] O) inner o t).trans
    (congrArg (fun p => o ⊗ₜ[k] p) hi)

def nativeKellerMixedBarExteriorRightNilSection21 {c a₁ : S}
    (vA : NativeHochShape31 S c a₁) (j n : ℤ) :
    NativeKellerMixedBarExteriorRightReduced21 F a b vA j n →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b
        (⟨c,b,vA,n,.nil b⟩ : NativeGraphKellerIndex21 b a₁) j 0 :=
  let O := (L.hom a₁ a).X j
  let A := nativeHochTensor31 L vA
  let P := (M.hom b (F.obj c)).X n
  let B := nativeHochTensor31 M (.nil b)
  let R := (M.hom b b).X 0
  let ins := (TensorProduct.mk k P B).flip (nativeHochPureTensor31 (L:=M) (.nil b) PUnit.unit)
  let put := (TensorProduct.mk k (A ⊗[k] (P ⊗[k] B)) R).flip (M.id b)
  TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (put.comp (TensorProduct.map (LinearMap.id : A →ₗ[k] A) ins))

theorem nativeKellerMixedBarExteriorRightNilSection_pure21 {c a₁ : S}
    (vA : NativeHochShape31 S c a₁) (j n : ℤ) (o : (L.hom a₁ a).X j)
    (x : nativeHochTensor31 L vA) (z : (M.hom b (F.obj c)).X n) :
    nativeKellerMixedBarExteriorRightNilSection21 F a b vA j n (o ⊗ₜ[k] (x ⊗ₜ[k] z)) =
      o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) (.nil b) PUnit.unit)) ⊗ₜ[k] M.id b) := by
  let O := (L.hom a₁ a).X j
  let A := nativeHochTensor31 L vA
  let P := (M.hom b (F.obj c)).X n
  let B := nativeHochTensor31 M (.nil b)
  let R := (M.hom b b).X 0
  let idA : A →ₗ[k] A := LinearMap.id
  let y₀ := nativeHochPureTensor31 (L:=M) (.nil b) PUnit.unit
  let ins := (TensorProduct.mk k P B).flip y₀
  let put := (TensorProduct.mk k (A ⊗[k] (P ⊗[k] B)) R).flip (M.id b)
  let core := put.comp (TensorProduct.map idA ins)
  have hc : core (x ⊗ₜ[k] z)=put (x ⊗ₜ[k] (z ⊗ₜ[k] y₀)) :=
    congrArg put (TensorProduct.map_tmul idA ins x z)
  exact (TensorProduct.map_tmul (LinearMap.id : O →ₗ[k] O) core o (x ⊗ₜ[k] z)).trans
    (congrArg (fun t => o ⊗ₜ[k] t) hc)

theorem nativeKellerMixedBarExteriorRightNil_degree21 {c a₁ : S} {b₁ : T}
    (vA : NativeHochShape31 S c a₁) (j : ℤ) {m r n : ℤ} (h : m+r=n) :
    nativeKellerMixedBarExteriorDegree21 (⟨c,b,vA,n,.nil b⟩ :
      NativeGraphKellerIndex21 b a₁) j 0 =
    nativeKellerMixedBarExteriorDegree21 (⟨c,b₁,vA,m,.nil b₁⟩ :
      NativeGraphKellerIndex21 b₁ a₁) j r := by
  change j+(((nativeHochDeg31 vA+(n+0))+0)+0)=j+(((nativeHochDeg31 vA+(m+0))+0)+r)
  omega

#print axioms nativeKellerMixedBarExteriorRightNilAug21
#print axioms nativeKellerMixedBarExteriorRightNilAug_pure21
#print axioms nativeKellerMixedBarExteriorRightNilSection21
#print axioms nativeKellerMixedBarExteriorRightNilSection_pure21
#print axioms nativeKellerMixedBarExteriorRightNil_degree21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
