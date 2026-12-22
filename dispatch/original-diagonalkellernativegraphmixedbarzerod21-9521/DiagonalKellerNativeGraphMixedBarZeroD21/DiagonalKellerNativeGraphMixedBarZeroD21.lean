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

private theorem nativeKellerMixedBarZero_signedSum_read21 {V W : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f g h : V →ₗ[k] W) (r s : ℤ) (x : V) (a b c : W)
    (ha : f x=a) (hb : g x=b) (hc : h x=c) :
    (f+twist r g+twist s h) x=a+twist r b+twist s c := by
  rw [LinearMap.add_apply,LinearMap.add_apply,nativeKellerMixedBarZero_twistLM_apply21,
    nativeKellerMixedBarZero_twistLM_apply21,ha,hb,hc]

private def nativeKellerMixedBarZeroDCell21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n) :
    NativeKellerMixedBarZeroCell21 F a b n i →ₗ[k] NativeKellerMixedBarZero21 F a b (n+1) :=
  nativeKellerMixedBarZeroDLeft21 F a b n i +
    twist i.leftDegree (nativeKellerMixedBarZeroDMiddle21 F a b n i) +
    twist (i.leftDegree+i.middleDegree) (nativeKellerMixedBarZeroDRight21 F a b n i)

def nativeKellerMixedBarZeroD21 (n : ℤ) :
    NativeKellerMixedBarZero21 F a b n →ₗ[k] NativeKellerMixedBarZero21 F a b (n+1) :=
  DirectSum.toModule k (NativeKellerMixedBarZeroIndex21 S T n)
    (NativeKellerMixedBarZero21 F a b (n+1)) (nativeKellerMixedBarZeroDCell21 F a b n)

private theorem nativeKellerMixedBarZeroMapL_tmul21 {U V W : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : U →ₗ[k] V) (x : U) (y : W) :
    TensorProduct.map f (LinearMap.id : W →ₗ[k] W) (x ⊗ₜ[k] y) = f x ⊗ₜ[k] y :=
  (TensorProduct.map_tmul f (LinearMap.id : W →ₗ[k] W) x y).trans
    (congrArg (fun t : W => f x ⊗ₜ[k] t) (LinearMap.id_apply y))

private theorem nativeKellerMixedBarZeroMapR_tmul21 {U V W : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (x : U) (y : V) :
    TensorProduct.map (LinearMap.id : U →ₗ[k] U) f (x ⊗ₜ[k] y) = x ⊗ₜ[k] f y :=
  (TensorProduct.map_tmul (LinearMap.id : U →ₗ[k] U) f x y).trans
    (congrArg (fun t : U => t ⊗ₜ[k] f y) (LinearMap.id_apply x))

private theorem nativeKellerMixedBarZeroDLeft_read21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n)
    (aOut : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (bOut : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarZeroDLeft21 F a b n i (aOut ⊗ₜ[k] (x ⊗ₜ[k] bOut)) =
      nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseLeft
        ((L.hom i.cutA a).d i.leftDegree aOut) x bOut :=
  congrArg (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T (n+1))
    (NativeKellerMixedBarZeroCell21 F a b (n+1)) i.raiseLeft)
    (nativeKellerMixedBarZeroMapL_tmul21 ((L.hom i.cutA a).d i.leftDegree) aOut (x ⊗ₜ[k] bOut))

private theorem nativeKellerMixedBarZeroDMiddle_read21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n)
    (aOut : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (bOut : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarZeroDMiddle21 F a b n i (aOut ⊗ₜ[k] (x ⊗ₜ[k] bOut)) =
      nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseMiddle aOut
        ((M.hom i.cutB (F.obj i.cutA)).d i.middleDegree x) bOut := by
  let B := (M.hom b i.cutB).X i.rightDegree
  let dm := (M.hom i.cutB (F.obj i.cutA)).d i.middleDegree
  exact congrArg (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T (n+1))
    (NativeKellerMixedBarZeroCell21 F a b (n+1)) i.raiseMiddle)
    ((nativeKellerMixedBarZeroMapR_tmul21
      (TensorProduct.map dm (LinearMap.id : B →ₗ[k] B)) aOut (x ⊗ₜ[k] bOut)).trans
      (congrArg (fun t => aOut ⊗ₜ[k] t) (nativeKellerMixedBarZeroMapL_tmul21 dm x bOut)))

private theorem nativeKellerMixedBarZeroDRight_read21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n)
    (aOut : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (bOut : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarZeroDRight21 F a b n i (aOut ⊗ₜ[k] (x ⊗ₜ[k] bOut)) =
      nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseRight aOut x
        ((M.hom b i.cutB).d i.rightDegree bOut) := by
  let P := (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree
  let dr := (M.hom b i.cutB).d i.rightDegree
  exact congrArg (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T (n+1))
    (NativeKellerMixedBarZeroCell21 F a b (n+1)) i.raiseRight)
    ((nativeKellerMixedBarZeroMapR_tmul21
      (TensorProduct.map (LinearMap.id : P →ₗ[k] P) dr) aOut (x ⊗ₜ[k] bOut)).trans
      (congrArg (fun t => aOut ⊗ₜ[k] t) (nativeKellerMixedBarZeroMapR_tmul21 dr x bOut)))

private theorem nativeKellerMixedBarZeroDCell_read21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n)
    (aOut : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (bOut : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarZeroDCell21 F a b n i (aOut ⊗ₜ[k] (x ⊗ₜ[k] bOut)) =
      nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseLeft
        ((L.hom i.cutA a).d i.leftDegree aOut) x bOut +
      twist i.leftDegree (nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseMiddle aOut
        ((M.hom i.cutB (F.obj i.cutA)).d i.middleDegree x) bOut) +
      twist (i.leftDegree+i.middleDegree) (nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseRight aOut x
        ((M.hom b i.cutB).d i.rightDegree bOut)) :=
  nativeKellerMixedBarZero_signedSum_read21
    (V:=NativeKellerMixedBarZeroCell21 F a b n i) (W:=NativeKellerMixedBarZero21 F a b (n+1))
    (nativeKellerMixedBarZeroDLeft21 F a b n i)
    (nativeKellerMixedBarZeroDMiddle21 F a b n i)
    (nativeKellerMixedBarZeroDRight21 F a b n i)
    i.leftDegree (i.leftDegree+i.middleDegree) (aOut ⊗ₜ[k] (x ⊗ₜ[k] bOut))
    (nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseLeft ((L.hom i.cutA a).d i.leftDegree aOut) x bOut)
    (nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseMiddle aOut
      ((M.hom i.cutB (F.obj i.cutA)).d i.middleDegree x) bOut)
    (nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseRight aOut x ((M.hom b i.cutB).d i.rightDegree bOut))
    (nativeKellerMixedBarZeroDLeft_read21 F a b n i aOut x bOut)
    (nativeKellerMixedBarZeroDMiddle_read21 F a b n i aOut x bOut)
    (nativeKellerMixedBarZeroDRight_read21 F a b n i aOut x bOut)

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
        ((M.hom b i.cutB).d i.rightDegree bOut)) :=
  (DirectSum.toModule_lof k (φ:=nativeKellerMixedBarZeroDCell21 F a b n) i
    (aOut ⊗ₜ[k] (x ⊗ₜ[k] bOut))).trans
    (nativeKellerMixedBarZeroDCell_read21 F a b n i aOut x bOut)

#print axioms nativeKellerMixedBarZeroD21
#print axioms nativeKellerMixedBarZeroD_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
