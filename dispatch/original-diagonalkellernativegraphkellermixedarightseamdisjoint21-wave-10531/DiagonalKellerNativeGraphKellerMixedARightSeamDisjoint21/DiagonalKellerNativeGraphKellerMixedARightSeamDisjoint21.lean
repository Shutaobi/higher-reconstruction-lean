import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightSeamFaces21
import HigherReconstruction.DiagonalKellerNativeHochBarSideAddPhase21

/-! Opposite native interior operations: a pure A face and the actual
P_F/B boundary. The original middle and B head are shared. A changes
only the suspended A phase, so the same right action occurs with
opposite sign. This is not the incident right Leibniz relation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

theorem nativeKellerMixedInternalARightSeam_disjointCross21
    {c a₁ : S} {b₀ b₁ b₂ : T}
    {v : NativeHochShape31 S c a₁} (u : NativeHochShape31 T b₀ b₁)
    (A : NativeKellerBarSideFace21 L v) (m p : ℤ) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,v,m,.cons (z:=b₂) p u⟩
    let U := nativeKellerMixedInternalFaceFromA21 F I A
    let V := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) v u m p
    let Rafter := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) A.target u m p
    let Aafter := nativeKellerMixedInternalFaceFromA21 F V.target A
    let K : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₁,A.target,m+p,u⟩
    let W := NativeGraphKellerCellInput21 F I
    let Z := NativeGraphKellerCellInput21 F K
    (Rafter.linear.comp U.linear : W →ₗ[k] Z) +
      (Aafter.linear.comp V.linear : W →ₗ[k] Z) = 0 := by
  intro I U V Rafter Aafter K W Z
  let X := nativeHochTensor31 L v
  let X' := nativeHochTensor31 L A.target
  let P := (M.hom b₂ (F.obj c)).X m
  let B := (M.hom b₁ b₂).X p
  let P' := (M.hom b₁ (F.obj c)).X (m+p)
  let Q := nativeHochTensor31 M u
  let Y := P ⊗[k] (B ⊗[k] Q)
  let Y' := P' ⊗[k] Q
  let idQ : Q →ₗ[k] Q := LinearMap.id
  let E := (TensorProduct.assoc k P B Q).symm.toLinearMap
  let μ : P ⊗[k] B →ₗ[k] P' :=
    nativeKellerMixedRightAction21 F (a:=c) (b₁:=b₁) (b₂:=b₂) m p
  let θ := nativeHochDeg31 v
  let θ' := nativeHochDeg31 A.target
  let G (h : ℤ) : Y →ₗ[k] Y' := (TensorProduct.map (twist h μ) idQ).comp E
  have phase : θ'=1+θ := A.rises.trans (add_comm θ 1)
  have hslot : twist θ' μ=twist 1 (twist θ μ) :=
    (congrArg (fun h : ℤ => twist h μ) phase).trans (DiagonalRight.twist_sum 1 θ μ)
  have hσ (y : Y) : G θ' y= -(G θ y) := by
    change (TensorProduct.map (twist θ' μ) idQ) (E y)=
      -((TensorProduct.map (twist θ μ) idQ) (E y))
    calc
      _ = (TensorProduct.map (twist 1 (twist θ μ)) idQ) (E y) :=
        congrArg (fun μ' => (TensorProduct.map μ' idQ) (E y)) hslot
      _ = (twist 1 (TensorProduct.map (twist θ μ) idQ)) (E y) :=
        LinearMap.congr_fun (nativeKellerBarTensorMap_twistLeft21 1 (twist θ μ) idQ) (E y)
      _ = _ := by simp only [twist,if_neg (show (1:ℤ)%2≠0 by decide),LinearMap.neg_apply]
  change (Rafter.linear.comp U.linear : X ⊗[k] Y →ₗ[k] X' ⊗[k] Y') +
    (Aafter.linear.comp V.linear : X ⊗[k] Y →ₗ[k] X' ⊗[k] Y') = 0
  apply TensorProduct.ext'
  intro x y
  let x' := A.linear x
  let w := x ⊗ₜ[k] y
  have hU : U.linear w=x' ⊗ₜ[k] y :=
    TensorProduct.map_tmul A.linear (LinearMap.id : Y →ₗ[k] Y) x y
  have hV : V.linear w=x ⊗ₜ[k] G θ y :=
    TensorProduct.map_tmul (LinearMap.id : X →ₗ[k] X) (G θ) x y
  have hR : Rafter.linear (x' ⊗ₜ[k] y)=x' ⊗ₜ[k] G θ' y :=
    TensorProduct.map_tmul (LinearMap.id : X' →ₗ[k] X') (G θ') x' y
  have hA : Aafter.linear (x ⊗ₜ[k] G θ y)=x' ⊗ₜ[k] G θ y :=
    TensorProduct.map_tmul A.linear (LinearMap.id : Y' →ₗ[k] Y') x (G θ y)
  change (Rafter.linear (U.linear w) : X' ⊗[k] Y')+
    (Aafter.linear (V.linear w) : X' ⊗[k] Y')=0
  calc
    _ = (x' ⊗ₜ[k] G θ' y)+(x' ⊗ₜ[k] G θ y) :=
      congrArg₂ (fun q r => q+r) ((congrArg Rafter.linear hU).trans hR)
        ((congrArg Aafter.linear hV).trans hA)
    _ = (x' ⊗ₜ[k] (-G θ y))+(x' ⊗ₜ[k] G θ y) :=
      congrArg (fun z : Y' => (x' ⊗ₜ[k] z)+(x' ⊗ₜ[k] G θ y)) (hσ y)
    _ = 0 := by rw [TensorProduct.tmul_neg,neg_add_cancel]

#print axioms nativeKellerMixedInternalARightSeam_disjointCross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
