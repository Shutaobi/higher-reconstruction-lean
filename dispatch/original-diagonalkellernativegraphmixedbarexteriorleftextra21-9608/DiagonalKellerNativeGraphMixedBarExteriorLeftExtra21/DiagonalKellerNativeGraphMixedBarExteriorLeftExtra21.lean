import HigherReconstruction.DiagonalKellerNativeGraphKellerLiteralHom21
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Left extra degeneracy on the original arbitrary-arity free mixed
bar cell. The interior is literally the already pinned A/P_F/B
tensor. The new left slot is the original exterior arrow, while
the replacement exterior is the literal unit of the same endpoint.
No extra mixed slot, no completion, and no contracting identity is
assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

abbrev NativeKellerMixedBarExteriorCell21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ) :=
  (L.hom a₁ a).X p ⊗[k] (NativeGraphKellerCellInput21 F I ⊗[k] (M.hom b b₀).X r)

def nativeKellerMixedBarExteriorDegree21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ) : ℤ :=
  p+(nativeGraphKellerCellOutDegree21 I 0+r)

private def nativeKellerMixedBarMoveLeftLM21
    {U A W B O : Type*} [AddCommGroup U] [Module k U] [AddCommGroup A] [Module k A]
    [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B] [AddCommGroup O] [Module k O]
    (e : O) : (U ⊗[k] ((A ⊗[k] W) ⊗[k] B)) →ₗ[k]
      (O ⊗[k] (((U ⊗[k] A) ⊗[k] W) ⊗[k] B)) :=
  (TensorProduct.mk k O (((U ⊗[k] A) ⊗[k] W) ⊗[k] B) e).comp
    ((TensorProduct.map (TensorProduct.assoc k U A W).symm.toLinearMap
      (LinearMap.id : B →ₗ[k] B)).comp
      (TensorProduct.assoc k U (A ⊗[k] W) B).symm.toLinearMap)

private theorem nativeKellerMixedBarMoveLeftLM_pure21
    {U A W B O : Type*} [AddCommGroup U] [Module k U] [AddCommGroup A] [Module k A]
    [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B] [AddCommGroup O] [Module k O]
    (e : O) (u : U) (x : A) (z : W) (y : B) :
    nativeKellerMixedBarMoveLeftLM21 e (u ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y)) =
      e ⊗ₜ[k] (((u ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y) := by
  change e ⊗ₜ[k]
    (TensorProduct.map (TensorProduct.assoc k U A W).symm.toLinearMap (LinearMap.id : B →ₗ[k] B)
      ((TensorProduct.assoc k U (A ⊗[k] W) B).symm (u ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y)))) =
      e ⊗ₜ[k] (((u ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y)
  rw [TensorProduct.assoc_symm_tmul,TensorProduct.map_tmul,LinearMap.id_apply]
  exact congrArg (fun t : (U ⊗[k] A) ⊗[k] W => e ⊗ₜ[k] (t ⊗ₜ[k] y))
    (TensorProduct.assoc_symm_tmul u x z)

def nativeKellerMixedBarExteriorLeftExtra21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b I p r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a p I) 0 r :=
  nativeKellerMixedBarMoveLeftLM21 (U:=(L.hom a₁ a).X p)
    (A:=nativeHochTensor31 L I.aPrefix)
    (W:=(M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)
    (B:=(M.hom b b₀).X r) (L.id a)

theorem nativeKellerMixedBarExteriorLeftExtra_pure21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ)
    (uA : (L.hom a₁ a).X p) (x : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)
    (uB : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorLeftExtra21 F a b I p r
        (uA ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] uB)) =
      L.id a ⊗ₜ[k] (((uA ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] uB) :=
  nativeKellerMixedBarMoveLeftLM_pure21 (L.id a) uA x z uB

theorem nativeKellerMixedBarExteriorLeftExtra_degree21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ) :
    nativeKellerMixedBarExteriorDegree21 (nativeGraphKellerIndexPrepend21 a p I) 0 r+1 =
      nativeKellerMixedBarExteriorDegree21 I p r := by
  change 0+((((p-1+nativeHochDeg31 I.aPrefix)+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0)+r)+1 =
    p+(((nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0)+r)
  omega

theorem nativeKellerMixedBarExteriorLeftExtra_arity21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p : ℤ) :
    nativeHochLength31 (nativeGraphKellerIndexPrepend21 a p I).aPrefix+
        nativeHochLength31 (nativeGraphKellerIndexPrepend21 a p I).bSuffix =
      (nativeHochLength31 I.aPrefix+nativeHochLength31 I.bSuffix)+1 := by
  change (nativeHochLength31 I.aPrefix+1)+nativeHochLength31 I.bSuffix =
    (nativeHochLength31 I.aPrefix+nativeHochLength31 I.bSuffix)+1
  omega

#print axioms nativeKellerMixedBarExteriorLeftExtra21
#print axioms nativeKellerMixedBarExteriorLeftExtra_pure21
#print axioms nativeKellerMixedBarExteriorLeftExtra_degree21
#print axioms nativeKellerMixedBarExteriorLeftExtra_arity21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
