import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightExtra21
import Mathlib.Algebra.DirectSum.Module

/-! The ordinary graded direct sum of the original all-arity exterior
cells. Its summands retain both ordered ends, the actual A/P_F/B index,
and both exterior degrees. The two exact extra degeneracies give
homogeneous degree-minus-one linear maps. This file does not assume
or assert the existence of a global differential or contraction. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

structure NativeKellerMixedBarExteriorIndex21 (S : Type w) (T : Type t) (n : ℤ) where
  rightEnd : T
  leftEnd : S
  inner : NativeGraphKellerIndex21 rightEnd leftEnd
  leftDegree : ℤ
  rightDegree : ℤ
  total : nativeKellerMixedBarExteriorDegree21 inner leftDegree rightDegree = n

abbrev NativeKellerMixedBarGradedExteriorCell21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :=
  NativeKellerMixedBarExteriorCell21 F a b i.inner i.leftDegree i.rightDegree

abbrev NativeKellerMixedBarExteriorTotal21 (n : ℤ) :=
  ⨁ i : NativeKellerMixedBarExteriorIndex21 S T n, NativeKellerMixedBarGradedExteriorCell21 F a b n i

def nativeKellerMixedBarExteriorTotalPut21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerMixedBarGradedExteriorCell21 F a b n i →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b n :=
  DirectSum.lof k (NativeKellerMixedBarExteriorIndex21 S T n)
    (NativeKellerMixedBarGradedExteriorCell21 F a b n) i

def nativeKellerMixedBarExteriorTotalRead21 {b₁ : T} {a₁ : S}
    (n : ℤ) (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b I j r →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b n :=
  if e : nativeKellerMixedBarExteriorDegree21 I j r=n then
    nativeKellerMixedBarExteriorTotalPut21 F a b n ⟨b₁,a₁,I,j,r,e⟩
  else 0

theorem nativeKellerMixedBarExteriorTotalRead_ofDegree21 {b₁ : T} {a₁ : S}
    (n : ℤ) (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 I j r=n) :
    nativeKellerMixedBarExteriorTotalRead21 F a b n I j r =
      nativeKellerMixedBarExteriorTotalPut21 F a b n ⟨b₁,a₁,I,j,r,e⟩ := by
  unfold nativeKellerMixedBarExteriorTotalRead21
  rw [dif_pos e]

def nativeKellerMixedBarExteriorLeftExtraIndex21 {n : ℤ}
    (a : S) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerMixedBarExteriorIndex21 S T (n-1) where
  rightEnd := i.rightEnd
  leftEnd := a
  inner := nativeGraphKellerIndexPrepend21 a i.leftDegree i.inner
  leftDegree := 0
  rightDegree := i.rightDegree
  total := by
    have h := nativeKellerMixedBarExteriorLeftExtra_degree21 (a:=a) i.inner i.leftDegree i.rightDegree
    have hi := i.total
    omega

def nativeKellerMixedBarExteriorRightExtraIndex21 {n : ℤ}
    (b : T) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerMixedBarExteriorIndex21 S T (n-1) where
  rightEnd := b
  leftEnd := i.leftEnd
  inner := nativeKellerMixedAppendLastB21 i.inner b i.rightDegree
  leftDegree := i.leftDegree
  rightDegree := 0
  total := by
    have h := nativeKellerMixedBarExteriorRightExtra_degree21 (b:=b) i.inner i.leftDegree i.rightDegree
    have hi := i.total
    omega

def nativeKellerMixedBarExteriorTotalLeftExtra21 (n : ℤ) :
    NativeKellerMixedBarExteriorTotal21 F a b n →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b (n-1) :=
  DirectSum.toModule k (NativeKellerMixedBarExteriorIndex21 S T n)
    (NativeKellerMixedBarExteriorTotal21 F a b (n-1)) (fun i =>
      (nativeKellerMixedBarExteriorTotalPut21 F a b (n-1) (nativeKellerMixedBarExteriorLeftExtraIndex21 a i)).comp
        (nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree))

def nativeKellerMixedBarExteriorTotalRightExtra21 (n : ℤ) :
    NativeKellerMixedBarExteriorTotal21 F a b n →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b (n-1) :=
  DirectSum.toModule k (NativeKellerMixedBarExteriorIndex21 S T n)
    (NativeKellerMixedBarExteriorTotal21 F a b (n-1)) (fun i =>
      (nativeKellerMixedBarExteriorTotalPut21 F a b (n-1) (nativeKellerMixedBarExteriorRightExtraIndex21 b i)).comp
        (nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree))

theorem nativeKellerMixedBarExteriorTotalLeftExtra_put21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalLeftExtra21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x) =
      nativeKellerMixedBarExteriorTotalPut21 F a b (n-1) (nativeKellerMixedBarExteriorLeftExtraIndex21 a i)
        (nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree x) := by
  simp only [nativeKellerMixedBarExteriorTotalLeftExtra21,nativeKellerMixedBarExteriorTotalPut21,
    DirectSum.toModule_lof,LinearMap.comp_apply]
  rfl

theorem nativeKellerMixedBarExteriorTotalRightExtra_put21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalRightExtra21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x) =
      nativeKellerMixedBarExteriorTotalPut21 F a b (n-1) (nativeKellerMixedBarExteriorRightExtraIndex21 b i)
        (nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree x) := by
  simp only [nativeKellerMixedBarExteriorTotalRightExtra21,nativeKellerMixedBarExteriorTotalPut21,
    DirectSum.toModule_lof,LinearMap.comp_apply]
  rfl

#print axioms nativeKellerMixedBarExteriorTotalRead_ofDegree21
#print axioms nativeKellerMixedBarExteriorTotalLeftExtra21
#print axioms nativeKellerMixedBarExteriorTotalRightExtra21
#print axioms nativeKellerMixedBarExteriorTotalLeftExtra_put21
#print axioms nativeKellerMixedBarExteriorTotalRightExtra_put21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
