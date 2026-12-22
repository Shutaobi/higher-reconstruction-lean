import HigherReconstruction.DiagonalKellerNativeGraphMixedShape21
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Two independently defined seams of the two-sided bar. The
middle P_F factor is unsuspended. With b₂(sa,sb)=(-1)^(|a|-1)s(ab),
the local action faces are -a·x and (-1)^|x| x·b. Tensor extension
crosses precisely the original preceding suspended A-prefix. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

def nativeKellerMixedLeftAction21 {a₀ a₁ : S} {b : T} (p m : ℤ) :
    ((L.hom a₀ a₁).X p ⊗[k] (M.hom b (F.obj a₀)).X m) →ₗ[k] (M.hom b (F.obj a₁)).X (p+m) :=
  -TensorProduct.lift (times F (A:=Sum.inr b) (B:=Sum.inl a₀) (C:=Sum.inl a₁) (rfl : p+m=p+m))

def nativeKellerMixedRightAction21 {a : S} {b₁ b₂ : T} (m p : ℤ) :
    ((M.hom b₂ (F.obj a)).X m ⊗[k] (M.hom b₁ b₂).X p) →ₗ[k] (M.hom b₁ (F.obj a)).X (m+p) :=
  twist m (TensorProduct.lift
    (times F (A:=Sum.inr b₁) (B:=Sum.inr b₂) (C:=Sum.inl a) (rfl : m+p=m+p)))

theorem nativeKellerMixedLeftAction_tmul21 {a₀ a₁ : S} {b : T} {p m : ℤ}
    (x : (L.hom a₀ a₁).X p) (z : (M.hom b (F.obj a₀)).X m) :
    nativeKellerMixedLeftAction21 F p m (x ⊗ₜ[k] z) =
      -M.m (a:=b) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : p+m=p+m) (F.push a₀ a₁ p x) z := by
  calc
    _ = -times F (A:=Sum.inr b) (B:=Sum.inl a₀) (C:=Sum.inl a₁) (rfl : p+m=p+m) x z := by
      let B : (L.hom a₀ a₁).X p →ₗ[k] (M.hom b (F.obj a₀)).X m →ₗ[k] (M.hom b (F.obj a₁)).X (p+m) :=
        times F (A:=Sum.inr b) (B:=Sum.inl a₀) (C:=Sum.inl a₁) (rfl : p+m=p+m)
      have hB : TensorProduct.lift B (x ⊗ₜ[k] z) = B x z := by
        simp only [TensorProduct.lift.tmul]
      exact congrArg (fun c : (M.hom b (F.obj a₁)).X (p+m) => -c) hB
    _ = _ := rfl

theorem nativeKellerMixedRightAction_tmul21 {a : S} {b₁ b₂ : T} {m p : ℤ}
    (z : (M.hom b₂ (F.obj a)).X m) (y : (M.hom b₁ b₂).X p) :
    nativeKellerMixedRightAction21 F m p (z ⊗ₜ[k] y) =
      twist m (M.m (a:=b₁) (b:=b₂) (c:=F.obj a) (rfl : m+p=m+p) z y) := by
  calc
    _ = twist m (times F (A:=Sum.inr b₁) (B:=Sum.inr b₂) (C:=Sum.inl a) (rfl : m+p=m+p) z y) := by
      let B : (M.hom b₂ (F.obj a)).X m →ₗ[k] (M.hom b₁ b₂).X p →ₗ[k] (M.hom b₁ (F.obj a)).X (m+p) :=
        times F (A:=Sum.inr b₁) (B:=Sum.inr b₂) (C:=Sum.inl a) (rfl : m+p=m+p)
      let T : ((M.hom b₂ (F.obj a)).X m ⊗[k] (M.hom b₁ b₂).X p) →ₗ[k] (M.hom b₁ (F.obj a)).X (m+p) :=
        TensorProduct.lift B
      have hT : T (z ⊗ₜ[k] y) = B z y := by
        simp only [T,TensorProduct.lift.tmul]
      have hs : (twist m T) (z ⊗ₜ[k] y) = twist m (T (z ⊗ₜ[k] y)) := by
        by_cases e : m%2=0
        · simp only [twist,if_pos e]
        · simp only [twist,if_neg e,LinearMap.neg_apply]
      exact hs.trans (congrArg (twist m) hT)
    _ = _ := rfl

def nativeKellerMixedLeftTensorAction21 {a₀ a₁ a₂ : S} {b₀ b : T}
    (v : NativeHochShape31 S a₁ a₂) (u : NativeHochShape31 T b₀ b) (p m : ℤ) :
    (nativeHochTensor31 L v ⊗[k] ((L.hom a₀ a₁).X p ⊗[k]
      ((M.hom b (F.obj a₀)).X m ⊗[k] nativeHochTensor31 M u))) →ₗ[k]
    (nativeHochTensor31 L v ⊗[k] ((M.hom b (F.obj a₁)).X (p+m) ⊗[k] nativeHochTensor31 M u)) :=
  TensorProduct.map LinearMap.id
    ((TensorProduct.map (twist (nativeHochDeg31 v) (nativeKellerMixedLeftAction21 F p m))
        LinearMap.id).comp
      (TensorProduct.assoc k ((L.hom a₀ a₁).X p) ((M.hom b (F.obj a₀)).X m)
        (nativeHochTensor31 M u)).symm.toLinearMap)

def nativeKellerMixedRightTensorAction21 {a a₁ : S} {b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b₁) (m p : ℤ) :
    (nativeHochTensor31 L v ⊗[k] ((M.hom b₂ (F.obj a)).X m ⊗[k]
      ((M.hom b₁ b₂).X p ⊗[k] nativeHochTensor31 M u))) →ₗ[k]
    (nativeHochTensor31 L v ⊗[k] ((M.hom b₁ (F.obj a)).X (m+p) ⊗[k] nativeHochTensor31 M u)) :=
  TensorProduct.map LinearMap.id
    ((TensorProduct.map (twist (nativeHochDeg31 v) (nativeKellerMixedRightAction21 F m p))
        LinearMap.id).comp
      (TensorProduct.assoc k ((M.hom b₂ (F.obj a)).X m) ((M.hom b₁ b₂).X p)
        (nativeHochTensor31 M u)).symm.toLinearMap)

theorem nativeKellerMixedLeftTensorAction_tmul21 {a₀ a₁ a₂ : S} {b₀ b : T} {p m : ℤ}
    (v : NativeHochShape31 S a₁ a₂) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTensor31 L v) (g : (L.hom a₀ a₁).X p)
    (z : (M.hom b (F.obj a₀)).X m) (y : nativeHochTensor31 M u) :
    nativeKellerMixedLeftTensorAction21 F v u p m (x ⊗ₜ[k] (g ⊗ₜ[k] (z ⊗ₜ[k] y))) =
      x ⊗ₜ[k] (twist (nativeHochDeg31 v)
        (-M.m (a:=b) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : p+m=p+m) (F.push a₀ a₁ p g) z) ⊗ₜ[k] y) := by
  by_cases e : nativeHochDeg31 v%2=0
  · simp only [nativeKellerMixedLeftTensorAction21,TensorProduct.map_tmul,LinearMap.id_apply,
      LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.assoc_symm_tmul,twist,if_pos e,
      nativeKellerMixedLeftAction_tmul21]
  · simp only [nativeKellerMixedLeftTensorAction21,TensorProduct.map_tmul,LinearMap.id_apply,
      LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.assoc_symm_tmul,twist,if_neg e,
      LinearMap.neg_apply,nativeKellerMixedLeftAction_tmul21]

theorem nativeKellerMixedRightTensorAction_tmul21 {a a₁ : S} {b₀ b₁ b₂ : T} {m p : ℤ}
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b₁)
    (x : nativeHochTensor31 L v) (z : (M.hom b₂ (F.obj a)).X m)
    (g : (M.hom b₁ b₂).X p) (y : nativeHochTensor31 M u) :
    nativeKellerMixedRightTensorAction21 F v u m p (x ⊗ₜ[k] (z ⊗ₜ[k] (g ⊗ₜ[k] y))) =
      x ⊗ₜ[k] (twist (nativeHochDeg31 v)
        (twist m (M.m (a:=b₁) (b:=b₂) (c:=F.obj a) (rfl : m+p=m+p) z g)) ⊗ₜ[k] y) := by
  by_cases e : nativeHochDeg31 v%2=0
  · simp only [nativeKellerMixedRightTensorAction21,TensorProduct.map_tmul,LinearMap.id_apply,
      LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.assoc_symm_tmul,twist,if_pos e,
      nativeKellerMixedRightAction_tmul21]
  · simp only [nativeKellerMixedRightTensorAction21,TensorProduct.map_tmul,LinearMap.id_apply,
      LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.assoc_symm_tmul,twist,if_neg e,
      LinearMap.neg_apply,nativeKellerMixedRightAction_tmul21]

#print axioms nativeKellerMixedLeftAction_tmul21
#print axioms nativeKellerMixedRightAction_tmul21
#print axioms nativeKellerMixedLeftTensorAction_tmul21
#print axioms nativeKellerMixedRightTensorAction_tmul21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
