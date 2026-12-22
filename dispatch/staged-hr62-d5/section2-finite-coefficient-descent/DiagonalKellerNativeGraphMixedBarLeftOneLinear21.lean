import HigherReconstruction.DiagonalKellerNativeGraphMixedBarLeftOneFaces21
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Linear exterior and seam faces of the literal unsuspended (1,0) cell.
No interchange of slots and no further sign enter tensor re-association.
The cell has total bar degree n+p-1 and the signed output has degree n+p. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

abbrev NativeKellerMixedBarLeftOneCell21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (a₀ : S) (p : ℤ) :=
  (L.hom i.cutA a).X i.leftDegree ⊗[k]
    ((L.hom a₀ i.cutA).X p ⊗[k]
      ((M.hom i.cutB (F.obj a₀)).X i.middleDegree ⊗[k] (M.hom b i.cutB).X i.rightDegree))

def nativeKellerMixedBarLeftOneOuterLM21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (a₀ : S) (p : ℤ) :
    NativeKellerMixedBarLeftOneCell21 F a b i a₀ p →ₗ[k] NativeKellerMixedBarZero21 F a b (n+p) := by
  let A := (L.hom i.cutA a).X i.leftDegree
  let U := (L.hom a₀ i.cutA).X p
  let P := (M.hom i.cutB (F.obj a₀)).X i.middleDegree
  let B := (M.hom b i.cutB).X i.rightDegree
  let mult : (A ⊗[k] U) →ₗ[k] (L.hom a₀ a).X (i.leftDegree+p) :=
    TensorProduct.lift (times F (A:=Sum.inl a₀) (B:=Sum.inl i.cutA) (C:=Sum.inl a)
      (rfl : i.leftDegree+p=i.leftDegree+p))
  exact (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T (n+p))
    (NativeKellerMixedBarZeroCell21 F a b (n+p)) (i.leftOneOuter a₀ p)).comp
      ((TensorProduct.map mult (LinearMap.id : (P ⊗[k] B) →ₗ[k] (P ⊗[k] B))).comp
        (TensorProduct.assoc k A U (P ⊗[k] B)).symm.toLinearMap)

def nativeKellerMixedBarLeftOneSeamLM21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (a₀ : S) (p : ℤ) :
    NativeKellerMixedBarLeftOneCell21 F a b i a₀ p →ₗ[k] NativeKellerMixedBarZero21 F a b (n+p) := by
  let A := (L.hom i.cutA a).X i.leftDegree
  let U := (L.hom a₀ i.cutA).X p
  let P := (M.hom i.cutB (F.obj a₀)).X i.middleDegree
  let B := (M.hom b i.cutB).X i.rightDegree
  let P' := (M.hom i.cutB (F.obj i.cutA)).X (p+i.middleDegree)
  let mult : (U ⊗[k] P) →ₗ[k] P' :=
    TensorProduct.lift (times F (A:=Sum.inr i.cutB) (B:=Sum.inl a₀) (C:=Sum.inl i.cutA)
      (rfl : p+i.middleDegree=p+i.middleDegree))
  let inner : (U ⊗[k] (P ⊗[k] B)) →ₗ[k] (P' ⊗[k] B) :=
    (TensorProduct.map mult (LinearMap.id : B →ₗ[k] B)).comp
      (TensorProduct.assoc k U P B).symm.toLinearMap
  exact (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T (n+p))
    (NativeKellerMixedBarZeroCell21 F a b (n+p)) (i.leftOneSeam p)).comp
      (TensorProduct.map (LinearMap.id : A →ₗ[k] A) inner)

def nativeKellerMixedBarLeftOneBoundaryLM21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (a₀ : S) (p : ℤ) :
    NativeKellerMixedBarLeftOneCell21 F a b i a₀ p →ₗ[k] NativeKellerMixedBarZero21 F a b (n+p) :=
  nativeKellerMixedBarLeftOneOuterLM21 F a b i a₀ p -
    nativeKellerMixedBarLeftOneSeamLM21 F a b i a₀ p

theorem nativeKellerMixedBarLeftOneOuterLM_pure21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (a₀ : S) (p : ℤ)
    (aOut : (L.hom i.cutA a).X i.leftDegree) (uA : (L.hom a₀ i.cutA).X p)
    (x : (M.hom i.cutB (F.obj a₀)).X i.middleDegree)
    (bOut : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarLeftOneOuterLM21 F a b i a₀ p
      (aOut ⊗ₜ[k] (uA ⊗ₜ[k] (x ⊗ₜ[k] bOut))) =
      nativeKellerMixedBarLeftOneOuterFace21 F a b i a₀ p aOut uA x bOut := by
  unfold nativeKellerMixedBarLeftOneOuterLM21 nativeKellerMixedBarLeftOneOuterFace21
    nativeKellerMixedBarZeroPure21
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul,TensorProduct.lift.tmul,LinearMap.id_apply]

theorem nativeKellerMixedBarLeftOneSeamLM_pure21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (a₀ : S) (p : ℤ)
    (aOut : (L.hom i.cutA a).X i.leftDegree) (uA : (L.hom a₀ i.cutA).X p)
    (x : (M.hom i.cutB (F.obj a₀)).X i.middleDegree)
    (bOut : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarLeftOneSeamLM21 F a b i a₀ p
      (aOut ⊗ₜ[k] (uA ⊗ₜ[k] (x ⊗ₜ[k] bOut))) =
      nativeKellerMixedBarLeftOneSeamFace21 F a b i a₀ p aOut uA x bOut := by
  unfold nativeKellerMixedBarLeftOneSeamLM21 nativeKellerMixedBarLeftOneSeamFace21
    nativeKellerMixedBarZeroPure21
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul,TensorProduct.lift.tmul,LinearMap.id_apply]

theorem nativeKellerMixedBarLeftOneBoundaryLM_pure21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (a₀ : S) (p : ℤ)
    (aOut : (L.hom i.cutA a).X i.leftDegree) (uA : (L.hom a₀ i.cutA).X p)
    (x : (M.hom i.cutB (F.obj a₀)).X i.middleDegree)
    (bOut : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarLeftOneBoundaryLM21 F a b i a₀ p
      (aOut ⊗ₜ[k] (uA ⊗ₜ[k] (x ⊗ₜ[k] bOut))) =
      nativeKellerMixedBarLeftOneBoundary21 F a b i a₀ p aOut uA x bOut := by
  simp only [nativeKellerMixedBarLeftOneBoundaryLM21,LinearMap.sub_apply,
    nativeKellerMixedBarLeftOneOuterLM_pure21,nativeKellerMixedBarLeftOneSeamLM_pure21,
    nativeKellerMixedBarLeftOneBoundary21]

#print axioms nativeKellerMixedBarLeftOneOuterLM21
#print axioms nativeKellerMixedBarLeftOneSeamLM21
#print axioms nativeKellerMixedBarLeftOneBoundaryLM21
#print axioms nativeKellerMixedBarLeftOneOuterLM_pure21
#print axioms nativeKellerMixedBarLeftOneSeamLM_pure21
#print axioms nativeKellerMixedBarLeftOneBoundaryLM_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
