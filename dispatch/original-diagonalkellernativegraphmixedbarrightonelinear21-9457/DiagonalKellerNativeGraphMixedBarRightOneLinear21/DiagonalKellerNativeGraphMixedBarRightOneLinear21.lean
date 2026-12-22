import HigherReconstruction.DiagonalKellerNativeGraphMixedBarRightOneFaces21
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Linear exterior and seam faces of the literal unsuspended (0,1) cell.
The original factors are outer-A, P_F, internal B, and outer-B.
In left arity zero the sign is exterior minus seam, without a new phase. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

abbrev NativeKellerMixedBarRightOneCell21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (b₁ : T) (p : ℤ) :=
  (L.hom i.cutA a).X i.leftDegree ⊗[k]
    ((M.hom b₁ (F.obj i.cutA)).X i.middleDegree ⊗[k]
      ((M.hom i.cutB b₁).X p ⊗[k] (M.hom b i.cutB).X i.rightDegree))

def nativeKellerMixedBarRightOneOuterLM21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (b₁ : T) (p : ℤ) :
    NativeKellerMixedBarRightOneCell21 F a b i b₁ p →ₗ[k] NativeKellerMixedBarZero21 F a b (n+p) := by
  let A := (L.hom i.cutA a).X i.leftDegree
  let P := (M.hom b₁ (F.obj i.cutA)).X i.middleDegree
  let U := (M.hom i.cutB b₁).X p
  let B := (M.hom b i.cutB).X i.rightDegree
  let mult : (U ⊗[k] B) →ₗ[k] (M.hom b b₁).X (p+i.rightDegree) :=
    TensorProduct.lift (times F (A:=Sum.inr b) (B:=Sum.inr i.cutB) (C:=Sum.inr b₁)
      (rfl : p+i.rightDegree=p+i.rightDegree))
  exact (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T (n+p))
    (NativeKellerMixedBarZeroCell21 F a b (n+p)) (i.rightOneOuter b₁ p)).comp
      (TensorProduct.map (LinearMap.id : A →ₗ[k] A)
        (TensorProduct.map (LinearMap.id : P →ₗ[k] P) mult))

def nativeKellerMixedBarRightOneSeamLM21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (b₁ : T) (p : ℤ) :
    NativeKellerMixedBarRightOneCell21 F a b i b₁ p →ₗ[k] NativeKellerMixedBarZero21 F a b (n+p) := by
  let A := (L.hom i.cutA a).X i.leftDegree
  let P := (M.hom b₁ (F.obj i.cutA)).X i.middleDegree
  let U := (M.hom i.cutB b₁).X p
  let B := (M.hom b i.cutB).X i.rightDegree
  let P' := (M.hom i.cutB (F.obj i.cutA)).X (i.middleDegree+p)
  let mult : (P ⊗[k] U) →ₗ[k] P' :=
    TensorProduct.lift (times F (A:=Sum.inr i.cutB) (B:=Sum.inr b₁) (C:=Sum.inl i.cutA)
      (rfl : i.middleDegree+p=i.middleDegree+p))
  let inner : (P ⊗[k] (U ⊗[k] B)) →ₗ[k] (P' ⊗[k] B) :=
    (TensorProduct.map mult (LinearMap.id : B →ₗ[k] B)).comp
      (TensorProduct.assoc k P U B).symm.toLinearMap
  exact (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T (n+p))
    (NativeKellerMixedBarZeroCell21 F a b (n+p)) (i.rightOneSeam p)).comp
      (TensorProduct.map (LinearMap.id : A →ₗ[k] A) inner)

def nativeKellerMixedBarRightOneBoundaryLM21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (b₁ : T) (p : ℤ) :
    NativeKellerMixedBarRightOneCell21 F a b i b₁ p →ₗ[k] NativeKellerMixedBarZero21 F a b (n+p) :=
  nativeKellerMixedBarRightOneOuterLM21 F a b i b₁ p -
    nativeKellerMixedBarRightOneSeamLM21 F a b i b₁ p

theorem nativeKellerMixedBarRightOneOuterLM_pure21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (b₁ : T) (p : ℤ)
    (aOut : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom b₁ (F.obj i.cutA)).X i.middleDegree) (uB : (M.hom i.cutB b₁).X p)
    (bOut : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarRightOneOuterLM21 F a b i b₁ p
      (aOut ⊗ₜ[k] (x ⊗ₜ[k] (uB ⊗ₜ[k] bOut))) =
      nativeKellerMixedBarRightOneOuterFace21 F a b i b₁ p aOut x uB bOut := by
  unfold nativeKellerMixedBarRightOneOuterLM21 nativeKellerMixedBarRightOneOuterFace21
    nativeKellerMixedBarZeroPure21
  let A := (L.hom i.cutA a).X i.leftDegree
  let P := (M.hom b₁ (F.obj i.cutA)).X i.middleDegree
  let U := (M.hom i.cutB b₁).X p
  let B := (M.hom b i.cutB).X i.rightDegree
  let W := (M.hom b b₁).X (p+i.rightDegree)
  let mul : U →ₗ[k] B →ₗ[k] W := times F (A:=Sum.inr b) (B:=Sum.inr i.cutB) (C:=Sum.inr b₁)
    (rfl : p+i.rightDegree=p+i.rightDegree)
  let t : U ⊗[k] B := uB ⊗ₜ[k] bOut
  let inner := TensorProduct.map (LinearMap.id : P →ₗ[k] P) (TensorProduct.lift mul)
  have hm : TensorProduct.lift mul t = mul uB bOut := by
    change TensorProduct.lift mul (uB ⊗ₜ[k] bOut) = _
    rw [TensorProduct.lift.tmul]
  have hi : inner (x ⊗ₜ[k] t) = x ⊗ₜ[k] mul uB bOut :=
    (TensorProduct.map_tmul (LinearMap.id : P →ₗ[k] P) (TensorProduct.lift mul) x t).trans
      (congrArg₂ (fun (z : P) (w : W) => z ⊗ₜ[k] w) (LinearMap.id_apply x) hm)
  have hw : TensorProduct.map (LinearMap.id : A →ₗ[k] A) inner (aOut ⊗ₜ[k] (x ⊗ₜ[k] t)) =
      aOut ⊗ₜ[k] (x ⊗ₜ[k] mul uB bOut) :=
    (TensorProduct.map_tmul (LinearMap.id : A →ₗ[k] A) inner aOut (x ⊗ₜ[k] t)).trans
      (congrArg₂ (fun (y : A) (r : P ⊗[k] W) => y ⊗ₜ[k] r) (LinearMap.id_apply aOut) hi)
  exact congrArg (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T (n+p))
    (NativeKellerMixedBarZeroCell21 F a b (n+p)) (i.rightOneOuter b₁ p)) hw

theorem nativeKellerMixedBarRightOneSeamLM_pure21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (b₁ : T) (p : ℤ)
    (aOut : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom b₁ (F.obj i.cutA)).X i.middleDegree) (uB : (M.hom i.cutB b₁).X p)
    (bOut : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarRightOneSeamLM21 F a b i b₁ p
      (aOut ⊗ₜ[k] (x ⊗ₜ[k] (uB ⊗ₜ[k] bOut))) =
      nativeKellerMixedBarRightOneSeamFace21 F a b i b₁ p aOut x uB bOut := by
  unfold nativeKellerMixedBarRightOneSeamLM21 nativeKellerMixedBarRightOneSeamFace21
    nativeKellerMixedBarZeroPure21
  let A := (L.hom i.cutA a).X i.leftDegree
  let B := (M.hom b i.cutB).X i.rightDegree
  let P := (M.hom b₁ (F.obj i.cutA)).X i.middleDegree
  let U := (M.hom i.cutB b₁).X p
  let W := (M.hom i.cutB (F.obj i.cutA)).X (i.middleDegree+p)
  let mul : P →ₗ[k] U →ₗ[k] W := times F (A:=Sum.inr i.cutB) (B:=Sum.inr b₁) (C:=Sum.inl i.cutA)
    (rfl : i.middleDegree+p=i.middleDegree+p)
  let e := (TensorProduct.assoc k P U B).symm
  let g := TensorProduct.map (TensorProduct.lift mul) (LinearMap.id : B →ₗ[k] B)
  let inner := g.comp e.toLinearMap
  let t : P ⊗[k] (U ⊗[k] B) := x ⊗ₜ[k] (uB ⊗ₜ[k] bOut)
  have hm : TensorProduct.lift mul (x ⊗ₜ[k] uB) = mul x uB := by
    rw [TensorProduct.lift.tmul]
  have hi : inner t = mul x uB ⊗ₜ[k] bOut :=
    (congrArg g (TensorProduct.assoc_symm_tmul x uB bOut)).trans
      ((TensorProduct.map_tmul (TensorProduct.lift mul) (LinearMap.id : B →ₗ[k] B)
          (x ⊗ₜ[k] uB) bOut).trans
        (congrArg₂ (fun (w : W) (r : B) => w ⊗ₜ[k] r) hm (LinearMap.id_apply bOut)))
  have hw : TensorProduct.map (LinearMap.id : A →ₗ[k] A) inner (aOut ⊗ₜ[k] t) =
      aOut ⊗ₜ[k] (mul x uB ⊗ₜ[k] bOut) :=
    (TensorProduct.map_tmul (LinearMap.id : A →ₗ[k] A) inner aOut t).trans
      (congrArg₂ (fun (y : A) (r : W ⊗[k] B) => y ⊗ₜ[k] r) (LinearMap.id_apply aOut) hi)
  exact congrArg (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T (n+p))
    (NativeKellerMixedBarZeroCell21 F a b (n+p)) (i.rightOneSeam p)) hw

theorem nativeKellerMixedBarRightOneBoundaryLM_pure21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (b₁ : T) (p : ℤ)
    (aOut : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom b₁ (F.obj i.cutA)).X i.middleDegree) (uB : (M.hom i.cutB b₁).X p)
    (bOut : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarRightOneBoundaryLM21 F a b i b₁ p
      (aOut ⊗ₜ[k] (x ⊗ₜ[k] (uB ⊗ₜ[k] bOut))) =
      nativeKellerMixedBarRightOneBoundary21 F a b i b₁ p aOut x uB bOut := by
  simp only [nativeKellerMixedBarRightOneBoundaryLM21,LinearMap.sub_apply,
    nativeKellerMixedBarRightOneOuterLM_pure21,nativeKellerMixedBarRightOneSeamLM_pure21,
    nativeKellerMixedBarRightOneBoundary21]

#print axioms nativeKellerMixedBarRightOneOuterLM21
#print axioms nativeKellerMixedBarRightOneSeamLM21
#print axioms nativeKellerMixedBarRightOneBoundaryLM21
#print axioms nativeKellerMixedBarRightOneOuterLM_pure21
#print axioms nativeKellerMixedBarRightOneSeamLM_pure21
#print axioms nativeKellerMixedBarRightOneBoundaryLM_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
