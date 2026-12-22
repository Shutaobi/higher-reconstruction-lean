import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftExtra21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightExterior21

/-! The actual right exterior bar face. Keep the original shorter
inside tensor, split off its actual appended last B letter by the
already checked LastBSplit, and multiply that arrow with the old
exterior B arrow in that order. The homogeneous phase is the
degree of the shorter inside and the left exterior, not the last
letter's degree. This does not construct other right faces. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorRightRawOuter21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j : ℤ) {p r n : ℤ} (h : p+r=n) :
    NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b₀ p) j r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b I j n :=
  let O := (L.hom a₁ a).X j
  let C := NativeGraphKellerCellInput21 F I
  let P := (M.hom b₀ b₁).X p
  let R := (M.hom b b₀).X r
  let idC : C →ₗ[k] C := LinearMap.id
  let idR : R →ₗ[k] R := LinearMap.id
  let E := nativeKellerMixedLastBSplit21 F I b₀ p
  let μ := TensorProduct.lift (M.m (a:=b) (b:=b₀) (c:=b₁) h)
  let inner := (TensorProduct.map idC μ).comp
    ((TensorProduct.assoc k C P R).toLinearMap.comp (TensorProduct.map E.toLinearMap idR))
  TensorProduct.map (LinearMap.id : O →ₗ[k] O) inner

theorem nativeKellerMixedBarExteriorRightRawOuter_split21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j : ℤ) {p r n : ℤ} (h : p+r=n)
    (o : (L.hom a₁ a).X j) (x : NativeGraphKellerCellInput21 F I)
    (y : (M.hom b₀ b₁).X p) (e : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ j h
      (o ⊗ₜ[k] (((nativeKellerMixedLastBSplit21 F I b₀ p).symm (x ⊗ₜ[k] y)) ⊗ₜ[k] e)) =
      o ⊗ₜ[k] (x ⊗ₜ[k] M.m (a:=b) (b:=b₀) (c:=b₁) h y e) := by
  let O := (L.hom a₁ a).X j
  let C := NativeGraphKellerCellInput21 F I
  let P := (M.hom b₀ b₁).X p
  let R := (M.hom b b₀).X r
  let idC : C →ₗ[k] C := LinearMap.id
  let idR : R →ₗ[k] R := LinearMap.id
  let E := nativeKellerMixedLastBSplit21 F I b₀ p
  let D := TensorProduct.assoc k C P R
  let μ := TensorProduct.lift (M.m (a:=b) (b:=b₀) (c:=b₁) h)
  let before := TensorProduct.map E.toLinearMap idR
  let finish := TensorProduct.map idC μ
  let inner := finish.comp (D.toLinearMap.comp before)
  let y₀ := E.symm (x ⊗ₜ[k] y)
  let q := y₀ ⊗ₜ[k] e
  let z := M.m (a:=b) (b:=b₀) (c:=b₁) h y e
  have hE : E y₀=x ⊗ₜ[k] y := E.apply_symm_apply _
  have h₀ : before q=(x ⊗ₜ[k] y) ⊗ₜ[k] e :=
    (TensorProduct.map_tmul E.toLinearMap idR y₀ e).trans
      (congrArg (fun t => t ⊗ₜ[k] e) hE)
  have hμ : μ (y ⊗ₜ[k] e)=z := TensorProduct.lift.tmul y e
  have h₁ : inner q=x ⊗ₜ[k] z := by
    change finish (D (before q))=_
    calc
      _ = finish (D ((x ⊗ₜ[k] y) ⊗ₜ[k] e)) := congrArg (fun t => finish (D t)) h₀
      _ = finish (x ⊗ₜ[k] (y ⊗ₜ[k] e)) := congrArg finish (TensorProduct.assoc_tmul x y e)
      _ = x ⊗ₜ[k] μ (y ⊗ₜ[k] e) := TensorProduct.map_tmul idC μ x (y ⊗ₜ[k] e)
      _ = _ := congrArg (fun t => x ⊗ₜ[k] t) hμ
  exact (TensorProduct.map_tmul (LinearMap.id : O →ₗ[k] O) inner o q).trans
    (congrArg (fun t => o ⊗ₜ[k] t) h₁)

def nativeKellerMixedBarExteriorRightSignedOuter21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j : ℤ) {p r n : ℤ} (h : p+r=n) :
    NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b₀ p) j r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b I j n :=
  -(twist (j+nativeGraphKellerCellOutDegree21 I 0)
    (nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ j h))

theorem nativeKellerMixedBarExteriorRightOuter_degree21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j : ℤ) {p r n : ℤ} (h : p+r=n) :
    nativeKellerMixedBarExteriorDegree21 I j n =
      nativeKellerMixedBarExteriorDegree21 (nativeKellerMixedAppendLastB21 I b₀ p) j r+1 := by
  have h₀ := nativeKellerMixedRightOuterDegree21 I b₀ p 0
  change j+(nativeGraphKellerCellOutDegree21 I 0+n) =
    j+(nativeGraphKellerCellOutDegree21 (nativeKellerMixedAppendLastB21 I b₀ p) 0+r)+1
  unfold nativeGraphKellerCellOutDegree21 at h₀ ⊢
  omega

#print axioms nativeKellerMixedBarExteriorRightRawOuter21
#print axioms nativeKellerMixedBarExteriorRightRawOuter_split21
#print axioms nativeKellerMixedBarExteriorRightSignedOuter21
#print axioms nativeKellerMixedBarExteriorRightOuter_degree21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
