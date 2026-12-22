import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroAug21


/-! The two length-(1,0) faces on one literal homogeneous graph-bar cell.
In the unsuspended bicomplex, exterior is face zero and seam is face one.
For an inserted A-arrow of degree p the input total degree is (n+p)-1.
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

def leftOneOuter (i : NativeKellerMixedBarZeroIndex21 S T n) (a₀ : S) (p : ℤ) :
    NativeKellerMixedBarZeroIndex21 S T (n+p) :=
  ⟨a₀,i.cutB,i.leftDegree+p,i.middleDegree,i.rightDegree,i.innerDegree,
    i.inner_eq,by have h := i.outer_eq; omega⟩

def leftOneSeam (i : NativeKellerMixedBarZeroIndex21 S T n) (p : ℤ) :
    NativeKellerMixedBarZeroIndex21 S T (n+p) :=
  ⟨i.cutA,i.cutB,i.leftDegree,p+i.middleDegree,i.rightDegree,p+i.innerDegree,
    by have h := i.inner_eq; omega,by have h := i.outer_eq; omega⟩
end NativeKellerMixedBarZeroIndex21

def nativeKellerMixedBarLeftOneOuterFace21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (a₀ : S) (p : ℤ)
    (aOut : (L.hom i.cutA a).X i.leftDegree) (uA : (L.hom a₀ i.cutA).X p)
    (x : (M.hom i.cutB (F.obj a₀)).X i.middleDegree)
    (bOut : (M.hom b i.cutB).X i.rightDegree) : NativeKellerMixedBarZero21 F a b (n+p) :=
  nativeKellerMixedBarZeroPure21 F a b (n+p) (i.leftOneOuter a₀ p)
    (times F (A:=Sum.inl a₀) (B:=Sum.inl i.cutA) (C:=Sum.inl a)
      (rfl : i.leftDegree+p=i.leftDegree+p) aOut uA) x bOut

def nativeKellerMixedBarLeftOneSeamFace21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (a₀ : S) (p : ℤ)
    (aOut : (L.hom i.cutA a).X i.leftDegree) (uA : (L.hom a₀ i.cutA).X p)
    (x : (M.hom i.cutB (F.obj a₀)).X i.middleDegree)
    (bOut : (M.hom b i.cutB).X i.rightDegree) : NativeKellerMixedBarZero21 F a b (n+p) :=
  nativeKellerMixedBarZeroPure21 F a b (n+p) (i.leftOneSeam p) aOut
    (times F (A:=Sum.inr i.cutB) (B:=Sum.inl a₀) (C:=Sum.inl i.cutA)
      (rfl : p+i.middleDegree=p+i.middleDegree) uA x) bOut

def nativeKellerMixedBarLeftOneBoundary21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (a₀ : S) (p : ℤ)
    (aOut : (L.hom i.cutA a).X i.leftDegree) (uA : (L.hom a₀ i.cutA).X p)
    (x : (M.hom i.cutB (F.obj a₀)).X i.middleDegree)
    (bOut : (M.hom b i.cutB).X i.rightDegree) : NativeKellerMixedBarZero21 F a b (n+p) :=
  nativeKellerMixedBarLeftOneOuterFace21 F a b i a₀ p aOut uA x bOut -
    nativeKellerMixedBarLeftOneSeamFace21 F a b i a₀ p aOut uA x bOut

theorem nativeKellerMixedBarZeroAug_leftOneBoundary21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (a₀ : S) (p : ℤ)
    (aOut : (L.hom i.cutA a).X i.leftDegree) (uA : (L.hom a₀ i.cutA).X p)
    (x : (M.hom i.cutB (F.obj a₀)).X i.middleDegree)
    (bOut : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarZeroAug21 F a b (n+p)
      (nativeKellerMixedBarLeftOneBoundary21 F a b i a₀ p aOut uA x bOut) = 0 := by
  unfold nativeKellerMixedBarLeftOneBoundary21
  rw [map_sub]
  apply sub_eq_zero.mpr
  unfold nativeKellerMixedBarLeftOneOuterFace21 nativeKellerMixedBarLeftOneSeamFace21
  simp only [nativeKellerMixedBarZeroAug_pure21]
  rcases i with ⟨a₁,b₀,j,q,r,inner,hin,hout⟩
  subst inner
  have h₀ : (j+p)+(q+r)=n+p := by omega
  have h₁ : j+(p+(q+r))=n+p := by omega
  have h₂ : (p+q)+r=p+(q+r) := by omega
  have outer := Table.Graph.assoc F
    (A:=Sum.inr b) (B:=Sum.inl a₀) (C:=Sum.inl a₁) (D:=Sum.inl a)
    (rfl : j+p=j+p) h₀ aOut uA
    (times F (A:=Sum.inr b) (B:=Sum.inr b₀) (C:=Sum.inl a₀) (rfl : q+r=q+r) x bOut)
  have seam := Table.Graph.assoc F
    (A:=Sum.inr b) (B:=Sum.inr b₀) (C:=Sum.inl a₀) (D:=Sum.inl a₁)
    (rfl : p+q=p+q) h₂ uA x bOut
  exact outer.trans
    (congrArg (times F (A:=Sum.inr b) (B:=Sum.inl a₁) (C:=Sum.inl a) h₁ aOut)
      seam.symm)

#print axioms nativeKellerMixedBarLeftOneOuterFace21
#print axioms nativeKellerMixedBarLeftOneSeamFace21
#print axioms nativeKellerMixedBarLeftOneBoundary21
#print axioms nativeKellerMixedBarZeroAug_leftOneBoundary21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
