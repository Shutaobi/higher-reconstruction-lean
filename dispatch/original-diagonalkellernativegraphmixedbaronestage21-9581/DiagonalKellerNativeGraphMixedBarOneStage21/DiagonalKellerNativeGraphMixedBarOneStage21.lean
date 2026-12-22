import HigherReconstruction.DiagonalKellerNativeGraphMixedBarLeftOneLinear21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarRightOneLinear21

/-! Sum the actual (1,0) and (0,1) cells over all original cuts
and homogeneous degrees, not over a quotient or a new word model.
The displayed index n is the unsuspended total degree, so input
total bar degree is n-1. The horizontal output lies in arity zero, n. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t z
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

structure NativeKellerMixedBarOneStageIndex21 (S : Type w) (T : Type t) (C : Type z) (n : ℤ) where
  baseDegree : ℤ
  base : NativeKellerMixedBarZeroIndex21 S T baseDegree
  cut : C
  internalDegree : ℤ
  total_eq : baseDegree+internalDegree=n

abbrev NativeKellerMixedBarLeftOneStage21 (n : ℤ) :=
  ⨁ i : NativeKellerMixedBarOneStageIndex21 S T S n,
    NativeKellerMixedBarLeftOneCell21 F a b i.base i.cut i.internalDegree

abbrev NativeKellerMixedBarRightOneStage21 (n : ℤ) :=
  ⨁ i : NativeKellerMixedBarOneStageIndex21 S T T n,
    NativeKellerMixedBarRightOneCell21 F a b i.base i.cut i.internalDegree

abbrev NativeKellerMixedBarOneStage21 (n : ℤ) :=
  NativeKellerMixedBarLeftOneStage21 F a b n × NativeKellerMixedBarRightOneStage21 F a b n

def nativeKellerMixedBarZeroDegreeTransport21 {m n : ℤ} (e : m=n) :
    NativeKellerMixedBarZero21 F a b m →ₗ[k] NativeKellerMixedBarZero21 F a b n := by
  cases e
  exact LinearMap.id

theorem nativeKellerMixedBarZeroDegreeTransport_apply21 {m n : ℤ} (e : m=n)
    (x : NativeKellerMixedBarZero21 F a b m) :
    nativeKellerMixedBarZeroDegreeTransport21 F a b e x =
      cast (congrArg (NativeKellerMixedBarZero21 F a b) e) x := by
  cases e
  rfl

def nativeKellerMixedBarLeftOneAtBoundary21 (n : ℤ)
    (i : NativeKellerMixedBarOneStageIndex21 S T S n) :
    NativeKellerMixedBarLeftOneCell21 F a b i.base i.cut i.internalDegree →ₗ[k]
      NativeKellerMixedBarZero21 F a b n :=
  (nativeKellerMixedBarZeroDegreeTransport21 F a b i.total_eq).comp
    (nativeKellerMixedBarLeftOneBoundaryLM21 F a b i.base i.cut i.internalDegree)

def nativeKellerMixedBarRightOneAtBoundary21 (n : ℤ)
    (i : NativeKellerMixedBarOneStageIndex21 S T T n) :
    NativeKellerMixedBarRightOneCell21 F a b i.base i.cut i.internalDegree →ₗ[k]
      NativeKellerMixedBarZero21 F a b n :=
  (nativeKellerMixedBarZeroDegreeTransport21 F a b i.total_eq).comp
    (nativeKellerMixedBarRightOneBoundaryLM21 F a b i.base i.cut i.internalDegree)

def nativeKellerMixedBarLeftOneStageBoundary21 (n : ℤ) :
    NativeKellerMixedBarLeftOneStage21 F a b n →ₗ[k] NativeKellerMixedBarZero21 F a b n :=
  DirectSum.toModule k (NativeKellerMixedBarOneStageIndex21 S T S n)
    (NativeKellerMixedBarZero21 F a b n) (nativeKellerMixedBarLeftOneAtBoundary21 F a b n)

def nativeKellerMixedBarRightOneStageBoundary21 (n : ℤ) :
    NativeKellerMixedBarRightOneStage21 F a b n →ₗ[k] NativeKellerMixedBarZero21 F a b n :=
  DirectSum.toModule k (NativeKellerMixedBarOneStageIndex21 S T T n)
    (NativeKellerMixedBarZero21 F a b n) (nativeKellerMixedBarRightOneAtBoundary21 F a b n)

private def nativeKellerMixedBarOneStageAdd21
    {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : U →ₗ[k] W) (g : V →ₗ[k] W) : (U × V) →ₗ[k] W :=
  f.comp (LinearMap.fst k U V) + g.comp (LinearMap.snd k U V)

private theorem nativeKellerMixedBarOneStageAdd_apply21
    {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : U →ₗ[k] W) (g : V →ₗ[k] W) (x : U) (y : V) :
    nativeKellerMixedBarOneStageAdd21 f g (x,y)=f x+g y := rfl

def nativeKellerMixedBarOneStageBoundary21 (n : ℤ) :=
  nativeKellerMixedBarOneStageAdd21
    (nativeKellerMixedBarLeftOneStageBoundary21 F a b n)
    (nativeKellerMixedBarRightOneStageBoundary21 F a b n)

theorem nativeKellerMixedBarOneStageBoundary_lof21 (n : ℤ)
    (i : NativeKellerMixedBarOneStageIndex21 S T S n) (j : NativeKellerMixedBarOneStageIndex21 S T T n)
    (x : NativeKellerMixedBarLeftOneCell21 F a b i.base i.cut i.internalDegree)
    (y : NativeKellerMixedBarRightOneCell21 F a b j.base j.cut j.internalDegree) :
    nativeKellerMixedBarOneStageBoundary21 F a b n
        (DirectSum.lof k (NativeKellerMixedBarOneStageIndex21 S T S n)
          (fun v => NativeKellerMixedBarLeftOneCell21 F a b v.base v.cut v.internalDegree) i x,
        DirectSum.lof k (NativeKellerMixedBarOneStageIndex21 S T T n)
          (fun v => NativeKellerMixedBarRightOneCell21 F a b v.base v.cut v.internalDegree) j y) =
      cast (congrArg (NativeKellerMixedBarZero21 F a b) i.total_eq)
          (nativeKellerMixedBarLeftOneBoundaryLM21 F a b i.base i.cut i.internalDegree x) +
        cast (congrArg (NativeKellerMixedBarZero21 F a b) j.total_eq)
          (nativeKellerMixedBarRightOneBoundaryLM21 F a b j.base j.cut j.internalDegree y) := by
  simp only [nativeKellerMixedBarOneStageBoundary21,nativeKellerMixedBarOneStageAdd_apply21,
    LinearMap.comp_apply,
    nativeKellerMixedBarLeftOneStageBoundary21,nativeKellerMixedBarRightOneStageBoundary21,
    DirectSum.toModule_lof,nativeKellerMixedBarLeftOneAtBoundary21,
    nativeKellerMixedBarRightOneAtBoundary21,nativeKellerMixedBarZeroDegreeTransport_apply21]

#print axioms nativeKellerMixedBarOneStageBoundary21
#print axioms nativeKellerMixedBarOneStageBoundary_lof21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
