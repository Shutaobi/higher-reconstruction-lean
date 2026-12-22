import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalFaces21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftASector21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightOuter21

/-! Actual all-arity exterior total differential on the original
ordinary direct sum. The left and right exterior products are selected
by the literal first A and last B views, with no such term at an empty
side. Between them is the original ordered one-P_F interior list; the
two exterior unary maps are included at their actual degrees. No square
zero or contracting identity is assumed in this construction. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorTotalLeftOuterFace21 {n : ℤ} {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeGraphKellerIndexPrepend21 a₂ p I) j r=n) :
    NativeKellerMixedBarExteriorTotalFace21 F a b n ⟨b₀,a₂,nativeGraphKellerIndexPrepend21 a₂ p I,j,r,e⟩ where
  target := ⟨b₀,a₁,I,j+p,r,by
    have h := e
    change j+(((p-1+nativeHochDeg31 I.aPrefix)+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0+r)=n at h
    change (j+p)+((nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0+r)=n+1
    omega⟩
  linear := nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)

def nativeKellerMixedBarExteriorTotalLeftOuterFaces21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) := by
  rcases i with ⟨b₀,a₁,⟨c,d,v,uM,uB⟩,j,r,e⟩
  cases v with
  | nil => exact []
  | @cons a₁ a₂ p uA =>
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,d,uA,uM,uB⟩
    exact [nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p r e]

theorem nativeKellerMixedBarExteriorTotalLeftOuterFaces_prepend21 {n : ℤ} {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeGraphKellerIndexPrepend21 a₂ p I) j r=n) :
    nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n
      ⟨b₀,a₂,nativeGraphKellerIndexPrepend21 a₂ p I,j,r,e⟩ =
    [nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p r e] := by
  rcases I with ⟨c,d,v,m,uB⟩
  rfl

def nativeKellerMixedBarExteriorTotalRightOuterFace21 {n : ℤ} {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeKellerMixedAppendLastB21 I b₀ p) j r=n) :
    NativeKellerMixedBarExteriorTotalFace21 F a b n ⟨b₀,a₁,nativeKellerMixedAppendLastB21 I b₀ p,j,r,e⟩ where
  target := ⟨b₁,a₁,I,j,p+r,by
    have h := e
    have hp := nativeKellerMixedRightOuterDegree21 I b₀ p 0
    unfold nativeKellerMixedBarExteriorDegree21 at h ⊢
    unfold nativeGraphKellerCellOutDegree21 at hp h ⊢
    omega⟩
  linear := nativeKellerMixedBarExteriorRightSignedOuter21 F a b I b₀ j (rfl : p+r=p+r)

private def nativeKellerMixedBarExteriorTotalRightOuterFromView21 {n : ℤ} {c a₁ : S} {b₀ b₂ : T}
    (v : NativeHochShape31 S c a₁) (uB : NativeHochShape31 T b₀ b₂) (m : ℤ)
    (h : NativeHochLastView21 b₀ uB) (j r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (⟨c,b₂,v,m,uB⟩ : NativeGraphKellerIndex21 b₀ a₁) j r=n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n ⟨b₀,a₁,⟨c,b₂,v,m,uB⟩,j,r,e⟩) := by
  cases h with
  | nil => exact []
  | last u p => exact [nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b ⟨c,_,v,m,u⟩ b₀ j p r e]

def nativeKellerMixedBarExteriorTotalRightOuterFaces21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) := by
  rcases i with ⟨b₀,a₁,⟨c,d,v,m,uB⟩,j,r,e⟩
  exact nativeKellerMixedBarExteriorTotalRightOuterFromView21 F a b v uB m (nativeHochLastView21 uB) j r e

theorem nativeKellerMixedBarExteriorTotalRightOuterFaces_append21 {n : ℤ} {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeKellerMixedAppendLastB21 I b₀ p) j r=n) :
    nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n
      ⟨b₀,a₁,nativeKellerMixedAppendLastB21 I b₀ p,j,r,e⟩ =
    [nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I b₀ j p r e] := by
  rcases I with ⟨c,d,v,m,uB⟩
  let U := nativeHochShapeAppend31 uB (.cons (z:=b₁) p (.nil b₀))
  let read := fun H : NativeHochLastView21 b₀ U =>
    nativeKellerMixedBarExteriorTotalRightOuterFromView21 F a b v U m H j r e
  exact congrArg read (nativeHochLastView_append21 uB b₀ p)

def nativeKellerMixedBarExteriorTotalFaces21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
  nativeKellerMixedBarExteriorTotalLeftD21 F a b n i ::
    (nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i ++
    nativeKellerMixedBarExteriorTotalInteriorFaces21 F a b n i ++
    nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i ++
    [nativeKellerMixedBarExteriorTotalRightD21 F a b n i])

def nativeKellerMixedBarExteriorTotalDCell21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerMixedBarGradedExteriorCell21 F a b n i →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b (n+1) :=
  ((nativeKellerMixedBarExteriorTotalFaces21 F a b n i).map (nativeKellerMixedBarExteriorTotalFaceRead21 F a b)).sum

def nativeKellerMixedBarExteriorTotalD21 (n : ℤ) :
    NativeKellerMixedBarExteriorTotal21 F a b n →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b (n+1) :=
  DirectSum.toModule k (NativeKellerMixedBarExteriorIndex21 S T n)
    (NativeKellerMixedBarExteriorTotal21 F a b (n+1)) (nativeKellerMixedBarExteriorTotalDCell21 F a b n)

theorem nativeKellerMixedBarExteriorTotalD_put21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x) =
      nativeKellerMixedBarExteriorTotalDCell21 F a b n i x := by
  simp only [nativeKellerMixedBarExteriorTotalD21,nativeKellerMixedBarExteriorTotalPut21,DirectSum.toModule_lof]

#print axioms nativeKellerMixedBarExteriorTotalLeftOuterFaces_prepend21
#print axioms nativeKellerMixedBarExteriorTotalRightOuterFaces_append21
#print axioms nativeKellerMixedBarExteriorTotalFaces21
#print axioms nativeKellerMixedBarExteriorTotalD21
#print axioms nativeKellerMixedBarExteriorTotalD_put21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
