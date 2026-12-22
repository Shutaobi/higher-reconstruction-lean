import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroAug21


/-! The two length-(0,1) faces on one literal homogeneous graph-bar cell.
Counting from the B exterior gives exterior minus seam; the horizontal
sign is +1 since the left arity is zero. Input total degree is (n+p)-1.
No identification with the suspended coefficient differential is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower
open scoped Classical

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

namespace NativeKellerMixedBarZeroIndex21
variable {n : ℤ}

def rightOneOuter (i : NativeKellerMixedBarZeroIndex21 S T n) (b₁ : T) (p : ℤ) :
    NativeKellerMixedBarZeroIndex21 S T (n+p) :=
  ⟨i.cutA,b₁,i.leftDegree,i.middleDegree,p+i.rightDegree,i.innerDegree+p,
    by have h := i.inner_eq; omega,by have h := i.outer_eq; omega⟩

def rightOneSeam (i : NativeKellerMixedBarZeroIndex21 S T n) (p : ℤ) :
    NativeKellerMixedBarZeroIndex21 S T (n+p) :=
  ⟨i.cutA,i.cutB,i.leftDegree,i.middleDegree+p,i.rightDegree,i.innerDegree+p,
    by have h := i.inner_eq; omega,by have h := i.outer_eq; omega⟩
end NativeKellerMixedBarZeroIndex21

def nativeKellerMixedBarRightOneOuterFace21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (b₁ : T) (p : ℤ)
    (aOut : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom b₁ (F.obj i.cutA)).X i.middleDegree) (uB : (M.hom i.cutB b₁).X p)
    (bOut : (M.hom b i.cutB).X i.rightDegree) : NativeKellerMixedBarZero21 F a b (n+p) :=
  nativeKellerMixedBarZeroPure21 F a b (n+p) (i.rightOneOuter b₁ p) aOut x
    (times F (A:=Sum.inr b) (B:=Sum.inr i.cutB) (C:=Sum.inr b₁)
      (rfl : p+i.rightDegree=p+i.rightDegree) uB bOut)

def nativeKellerMixedBarRightOneSeamFace21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (b₁ : T) (p : ℤ)
    (aOut : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom b₁ (F.obj i.cutA)).X i.middleDegree) (uB : (M.hom i.cutB b₁).X p)
    (bOut : (M.hom b i.cutB).X i.rightDegree) : NativeKellerMixedBarZero21 F a b (n+p) :=
  nativeKellerMixedBarZeroPure21 F a b (n+p) (i.rightOneSeam p) aOut
    (times F (A:=Sum.inr i.cutB) (B:=Sum.inr b₁) (C:=Sum.inl i.cutA)
      (rfl : i.middleDegree+p=i.middleDegree+p) x uB) bOut

def nativeKellerMixedBarRightOneBoundary21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (b₁ : T) (p : ℤ)
    (aOut : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom b₁ (F.obj i.cutA)).X i.middleDegree) (uB : (M.hom i.cutB b₁).X p)
    (bOut : (M.hom b i.cutB).X i.rightDegree) : NativeKellerMixedBarZero21 F a b (n+p) :=
  nativeKellerMixedBarRightOneOuterFace21 F a b i b₁ p aOut x uB bOut -
    nativeKellerMixedBarRightOneSeamFace21 F a b i b₁ p aOut x uB bOut

theorem nativeKellerMixedBarZeroAug_rightOneBoundary21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (b₁ : T) (p : ℤ)
    (aOut : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom b₁ (F.obj i.cutA)).X i.middleDegree) (uB : (M.hom i.cutB b₁).X p)
    (bOut : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarZeroAug21 F a b (n+p)
      (nativeKellerMixedBarRightOneBoundary21 F a b i b₁ p aOut x uB bOut) = 0 := by
  unfold nativeKellerMixedBarRightOneBoundary21
  rw [map_sub]
  apply sub_eq_zero.mpr
  unfold nativeKellerMixedBarRightOneOuterFace21 nativeKellerMixedBarRightOneSeamFace21
  simp only [nativeKellerMixedBarZeroAug_pure21]
  have h0 := (i.rightOneSeam p).outer_eq
  have h1 := (i.rightOneSeam p).inner_eq
  have seam := Table.Graph.assoc F
    (A:=Sum.inr b) (B:=Sum.inr i.cutB) (C:=Sum.inr b₁) (D:=Sum.inl i.cutA)
    (rfl : i.middleDegree+p=i.middleDegree+p) h1 x uB bOut
  exact congrArg
    (times F (A:=Sum.inr b) (B:=Sum.inl i.cutA) (C:=Sum.inl a) h0 aOut) seam.symm

#print axioms nativeKellerMixedBarRightOneOuterFace21
#print axioms nativeKellerMixedBarRightOneSeamFace21
#print axioms nativeKellerMixedBarRightOneBoundary21
#print axioms nativeKellerMixedBarZeroAug_rightOneBoundary21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
