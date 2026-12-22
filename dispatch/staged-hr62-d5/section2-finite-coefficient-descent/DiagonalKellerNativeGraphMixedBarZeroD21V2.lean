import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroAug21

/-! Internal tensor differential on the same free arity-(0,0)
graph family. All three slots are unsuspended. This has no
positive-arity faces and does not assert a bar contraction. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

namespace NativeKellerMixedBarZeroIndex21
variable {n : ℤ}

def raiseLeft (i : NativeKellerMixedBarZeroIndex21 S T n) :
    NativeKellerMixedBarZeroIndex21 S T (n+1) :=
  ⟨i.cutA,i.cutB,i.leftDegree+1,i.middleDegree,i.rightDegree,i.innerDegree,i.inner_eq,
    by have h := i.outer_eq; omega⟩

def raiseMiddle (i : NativeKellerMixedBarZeroIndex21 S T n) :
    NativeKellerMixedBarZeroIndex21 S T (n+1) :=
  ⟨i.cutA,i.cutB,i.leftDegree,i.middleDegree+1,i.rightDegree,i.innerDegree+1,
    by have h := i.inner_eq; omega,
    by have h := i.outer_eq; omega⟩

def raiseRight (i : NativeKellerMixedBarZeroIndex21 S T n) :
    NativeKellerMixedBarZeroIndex21 S T (n+1) :=
  ⟨i.cutA,i.cutB,i.leftDegree,i.middleDegree,i.rightDegree+1,i.innerDegree+1,
    by have h := i.inner_eq; omega,
    by have h := i.outer_eq; omega⟩
end NativeKellerMixedBarZeroIndex21

private def nativeKellerMixedBarZeroDLeft21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n) :
    NativeKellerMixedBarZeroCell21 F a b n i →ₗ[k] NativeKellerMixedBarZero21 F a b (n+1) :=
  (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T (n+1))
    (NativeKellerMixedBarZeroCell21 F a b (n+1)) i.raiseLeft).comp
      (TensorProduct.map ((L.hom i.cutA a).d i.leftDegree) LinearMap.id)

private def nativeKellerMixedBarZeroDMiddle21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n) :
    NativeKellerMixedBarZeroCell21 F a b n i →ₗ[k] NativeKellerMixedBarZero21 F a b (n+1) :=
  (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T (n+1))
    (NativeKellerMixedBarZeroCell21 F a b (n+1)) i.raiseMiddle).comp
      (TensorProduct.map LinearMap.id
        (TensorProduct.map ((M.hom i.cutB (F.obj i.cutA)).d i.middleDegree) LinearMap.id))

private def nativeKellerMixedBarZeroDRight21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n) :
    NativeKellerMixedBarZeroCell21 F a b n i →ₗ[k] NativeKellerMixedBarZero21 F a b (n+1) :=
  (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T (n+1))
    (NativeKellerMixedBarZeroCell21 F a b (n+1)) i.raiseRight).comp
      (TensorProduct.map LinearMap.id
        (TensorProduct.map LinearMap.id ((M.hom b i.cutB).d i.rightDegree)))

private theorem nativeKellerMixedBarZero_twistLM_apply21 {V W : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (d : ℤ) (g : V →ₗ[k] W) (x : V) : (twist d g) x = twist d (g x) := by
  by_cases h : d%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply]

private def nativeKellerMixedBarZeroDCell21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n) :
    NativeKellerMixedBarZeroCell21 F a b n i →ₗ[k] NativeKellerMixedBarZero21 F a b (n+1) :=
  nativeKellerMixedBarZeroDLeft21 F a b n i +
    twist i.leftDegree (nativeKellerMixedBarZeroDMiddle21 F a b n i) +
    twist (i.leftDegree+i.middleDegree) (nativeKellerMixedBarZeroDRight21 F a b n i)

def nativeKellerMixedBarZeroD21 (n : ℤ) :
    NativeKellerMixedBarZero21 F a b n →ₗ[k] NativeKellerMixedBarZero21 F a b (n+1) :=
  DirectSum.toModule k (NativeKellerMixedBarZeroIndex21 S T n)
    (NativeKellerMixedBarZero21 F a b (n+1)) (nativeKellerMixedBarZeroDCell21 F a b n)

theorem nativeKellerMixedBarZeroD_pure21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n)
    (aOut : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (bOut : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarZeroD21 F a b n (nativeKellerMixedBarZeroPure21 F a b n i aOut x bOut) =
      nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseLeft
        ((L.hom i.cutA a).d i.leftDegree aOut) x bOut +
      twist i.leftDegree (nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseMiddle aOut
        ((M.hom i.cutB (F.obj i.cutA)).d i.middleDegree x) bOut) +
      twist (i.leftDegree+i.middleDegree) (nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseRight aOut x
        ((M.hom b i.cutB).d i.rightDegree bOut)) := by
  simp only [nativeKellerMixedBarZeroD21,nativeKellerMixedBarZeroPure21,DirectSum.toModule_lof,
    nativeKellerMixedBarZeroDCell21,LinearMap.add_apply,nativeKellerMixedBarZero_twistLM_apply21,
    nativeKellerMixedBarZeroDLeft21,nativeKellerMixedBarZeroDMiddle21,nativeKellerMixedBarZeroDRight21,
    LinearMap.comp_apply,TensorProduct.map_tmul]
  simp only [LinearMap.id_apply]

#print axioms nativeKellerMixedBarZeroD21
#print axioms nativeKellerMixedBarZeroD_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
