import HigherReconstruction.DiagonalGraphTable
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! Arity (0,0) of the original free mixed two-sided bar.
The two exterior arrows and the graph bimodule slot are all
unsuspended. No balanced quotient is taken: the source is the
finite-support sum over actual cuts and homogeneous indices.
The augmentation and the unit section are literal graph operations. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

structure NativeKellerMixedBarZeroIndex21 (S : Type w) (T : Type t) (n : ℤ) where
  cutA : S
  cutB : T
  leftDegree : ℤ
  middleDegree : ℤ
  rightDegree : ℤ
  innerDegree : ℤ
  inner_eq : middleDegree+rightDegree=innerDegree
  outer_eq : leftDegree+innerDegree=n

abbrev NativeKellerMixedBarZeroCell21 (n : ℤ)
    (i : NativeKellerMixedBarZeroIndex21 S T n) :=
  (L.hom i.cutA a).X i.leftDegree ⊗[k]
    ((M.hom i.cutB (F.obj i.cutA)).X i.middleDegree ⊗[k]
      (M.hom b i.cutB).X i.rightDegree)

abbrev NativeKellerMixedBarZero21 (n : ℤ) :=
  ⨁ i : NativeKellerMixedBarZeroIndex21 S T n, NativeKellerMixedBarZeroCell21 F a b n i

def nativeKellerMixedBarZeroPure21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n)
    (aOut : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (bOut : (M.hom b i.cutB).X i.rightDegree) : NativeKellerMixedBarZero21 F a b n :=
  DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T n)
    (NativeKellerMixedBarZeroCell21 F a b n) i (aOut ⊗ₜ[k] (x ⊗ₜ[k] bOut))

private def nativeKellerMixedBarZeroRightEval21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n) :
    ((M.hom i.cutB (F.obj i.cutA)).X i.middleDegree ⊗[k] (M.hom b i.cutB).X i.rightDegree) →ₗ[k]
      (M.hom b (F.obj i.cutA)).X i.innerDegree :=
  TensorProduct.lift
    (times F (A:=Sum.inr b) (B:=Sum.inr i.cutB) (C:=Sum.inl i.cutA) i.inner_eq)

private def nativeKellerMixedBarZeroAugCell21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n) :
    NativeKellerMixedBarZeroCell21 F a b n i →ₗ[k] (M.hom b (F.obj a)).X n :=
  (TensorProduct.lift
    (times F (A:=Sum.inr b) (B:=Sum.inl i.cutA) (C:=Sum.inl a) i.outer_eq)).comp
      (TensorProduct.map LinearMap.id (nativeKellerMixedBarZeroRightEval21 F b n i))

def nativeKellerMixedBarZeroAug21 (n : ℤ) :
    NativeKellerMixedBarZero21 F a b n →ₗ[k] (M.hom b (F.obj a)).X n :=
  DirectSum.toModule k (NativeKellerMixedBarZeroIndex21 S T n)
    ((M.hom b (F.obj a)).X n) (nativeKellerMixedBarZeroAugCell21 F a b n)

theorem nativeKellerMixedBarZeroAug_pure21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n)
    (aOut : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (bOut : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarZeroAug21 F a b n (nativeKellerMixedBarZeroPure21 F a b n i aOut x bOut) =
      times F (A:=Sum.inr b) (B:=Sum.inl i.cutA) (C:=Sum.inl a) i.outer_eq aOut
        (times F (A:=Sum.inr b) (B:=Sum.inr i.cutB) (C:=Sum.inl i.cutA) i.inner_eq x bOut) := by
  simp only [nativeKellerMixedBarZeroAug21,nativeKellerMixedBarZeroPure21,DirectSum.toModule_lof]
  change TensorProduct.lift
      (times F (A:=Sum.inr b) (B:=Sum.inl i.cutA) (C:=Sum.inl a) i.outer_eq)
      ((TensorProduct.map LinearMap.id
        (TensorProduct.lift
          (times F (A:=Sum.inr b) (B:=Sum.inr i.cutB) (C:=Sum.inl i.cutA) i.inner_eq)))
        (aOut ⊗ₜ[k] (x ⊗ₜ[k] bOut))) = _
  simp only [TensorProduct.map_tmul,TensorProduct.lift.tmul,LinearMap.id_apply]

def nativeKellerMixedBarZeroUnitIndex21 (n : ℤ) : NativeKellerMixedBarZeroIndex21 S T n :=
  ⟨a,b,0,n,0,n,add_zero n,zero_add n⟩

def nativeKellerMixedBarZeroSection21 (n : ℤ) :
    (M.hom b (F.obj a)).X n →ₗ[k] NativeKellerMixedBarZero21 F a b n := by
  let i := nativeKellerMixedBarZeroUnitIndex21 a b n
  let V := (M.hom b (F.obj a)).X n
  let U := (M.hom b b).X 0
  let T₀ := (L.hom a a).X 0
  let putRight : V →ₗ[k] (V ⊗[k] U) := (TensorProduct.mk k V U).flip (M.id b)
  let putLeft : (V ⊗[k] U) →ₗ[k] NativeKellerMixedBarZeroCell21 F a b n i :=
    TensorProduct.mk k T₀ (V ⊗[k] U) (L.id a)
  exact (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T n)
    (NativeKellerMixedBarZeroCell21 F a b n) i).comp (putLeft.comp putRight)

theorem nativeKellerMixedBarZeroSection_pure21 (n : ℤ) (x : (M.hom b (F.obj a)).X n) :
    nativeKellerMixedBarZeroSection21 F a b n x =
      nativeKellerMixedBarZeroPure21 F a b n (nativeKellerMixedBarZeroUnitIndex21 a b n)
        (L.id a) x (M.id b) := rfl

theorem nativeKellerMixedBarZeroAug_section21 (n : ℤ) (x : (M.hom b (F.obj a)).X n) :
    nativeKellerMixedBarZeroAug21 F a b n (nativeKellerMixedBarZeroSection21 F a b n x) = x := by
  rw [nativeKellerMixedBarZeroSection_pure21,nativeKellerMixedBarZeroAug_pure21]
  have hR : times F (A:=Sum.inr b) (B:=Sum.inr b) (C:=Sum.inl a) (add_zero n) x (M.id b)=x :=
    (Table.Graph.unit F (s:=Sum.inr b) (t:=Sum.inl a) x).2
  have hL : times F (A:=Sum.inr b) (B:=Sum.inl a) (C:=Sum.inl a) (zero_add n) (L.id a) x=x :=
    (Table.Graph.unit F (s:=Sum.inr b) (t:=Sum.inl a) x).1
  exact (congrArg
    (times F (A:=Sum.inr b) (B:=Sum.inl a) (C:=Sum.inl a) (zero_add n) (L.id a)) hR).trans hL

#print axioms nativeKellerMixedBarZeroAug21
#print axioms nativeKellerMixedBarZeroAug_pure21
#print axioms nativeKellerMixedBarZeroSection_pure21
#print axioms nativeKellerMixedBarZeroAug_section21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
