import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotal21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftExtraVertical21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightVertical21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightInherited21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedInternalFaces21

/-! The actual degree-one rows used by the total exterior differential.
The interior is the original ordered one-P_F roster, with the one
exterior-left Koszul crossing. The two exterior unary rows are the
original tensor differentials on those unchanged Hom factors. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

structure NativeKellerMixedBarExteriorTotalFace21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) where
  target : NativeKellerMixedBarExteriorIndex21 S T (n+1)
  linear : NativeKellerMixedBarGradedExteriorCell21 F a b n i →ₗ[k]
    NativeKellerMixedBarGradedExteriorCell21 F a b (n+1) target

def nativeKellerMixedBarExteriorTotalFaceRead21 {n : ℤ} {i : NativeKellerMixedBarExteriorIndex21 S T n}
    (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i) :
    NativeKellerMixedBarGradedExteriorCell21 F a b n i →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b (n+1) :=
  (nativeKellerMixedBarExteriorTotalPut21 F a b (n+1) f.target).comp f.linear

def nativeKellerMixedBarExteriorTotalLeftD21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerMixedBarExteriorTotalFace21 F a b n i where
  target := ⟨i.rightEnd,i.leftEnd,i.inner,i.leftDegree+1,i.rightDegree,by
    have h := i.total
    unfold nativeKellerMixedBarExteriorDegree21 at h ⊢
    omega⟩
  linear := nativeKellerMixedBarExteriorLeftOutsideD21 F a b i.inner i.leftDegree i.rightDegree

def nativeKellerMixedBarExteriorTotalRightD21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerMixedBarExteriorTotalFace21 F a b n i where
  target := ⟨i.rightEnd,i.leftEnd,i.inner,i.leftDegree,i.rightDegree+1,by
    have h := i.total
    unfold nativeKellerMixedBarExteriorDegree21 at h ⊢
    omega⟩
  linear := nativeKellerMixedBarExteriorRightOutsideD21 F a b i.inner i.leftDegree i.rightDegree

def nativeKellerMixedBarExteriorTotalInteriorFace21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (f : NativeKellerMixedInternalFace21 F i.inner) :
    NativeKellerMixedBarExteriorTotalFace21 F a b n i where
  target := ⟨i.rightEnd,i.leftEnd,f.target,i.leftDegree,i.rightDegree,by
    have h := i.total
    have hf : nativeGraphKellerCellOutDegree21 f.target 0 = nativeGraphKellerCellOutDegree21 i.inner 0+1 := by
      have hf' := f.degree_match 0
      unfold nativeGraphKellerCellOutDegree21 at hf' ⊢
      omega
    unfold nativeKellerMixedBarExteriorDegree21 at h ⊢
    omega⟩
  linear := twist i.leftDegree
    (nativeKellerMixedBarExteriorCarryInside21 F a b i.inner f i.leftDegree i.rightDegree)

def nativeKellerMixedBarExteriorTotalInteriorFaces21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
  (nativeKellerMixedInternalFaces21 F i.inner).map (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i)

theorem nativeKellerMixedBarExteriorTotalInteriorRead21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (f : NativeKellerMixedInternalFace21 F i.inner) :
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i f)) =
      (nativeKellerMixedBarExteriorTotalRead21 F a b (n+1) f.target i.leftDegree i.rightDegree).comp
        (twist i.leftDegree (nativeKellerMixedBarExteriorCarryInside21 F a b i.inner f i.leftDegree i.rightDegree)) := by
  let J := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i f
  let df := twist i.leftDegree (nativeKellerMixedBarExteriorCarryInside21 F a b i.inner f i.leftDegree i.rightDegree)
  have h : nativeKellerMixedBarExteriorDegree21 f.target i.leftDegree i.rightDegree=n+1 := J.target.total
  have he := nativeKellerMixedBarExteriorTotalRead_ofDegree21 F a b (n+1) f.target i.leftDegree i.rightDegree h
  change (nativeKellerMixedBarExteriorTotalPut21 F a b (n+1) J.target).comp df =
    (nativeKellerMixedBarExteriorTotalRead21 F a b (n+1) f.target i.leftDegree i.rightDegree).comp df
  exact congrArg (fun r => r.comp df) he.symm

#print axioms nativeKellerMixedBarExteriorTotalFaceRead21
#print axioms nativeKellerMixedBarExteriorTotalLeftD21
#print axioms nativeKellerMixedBarExteriorTotalRightD21
#print axioms nativeKellerMixedBarExteriorTotalInteriorFaces21
#print axioms nativeKellerMixedBarExteriorTotalInteriorRead21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
