import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeHochBarSideUnaryLast21

/-! The actual last unary occurrence after the signed right extra.
Its literal dependent target is the same shorter index with its
appended exterior arrow raised by one; this is an equality of
original shapes, not an identification by definition. The other
new vertical face differentiates the closed exterior unit. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorRightInsertedUnarySide21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerBarSideFace21 M (nativeKellerMixedBarExteriorRightExtraIndex21 b i).inner.bSuffix :=
  nativeKellerSideUnaryLast21 M i.inner.bSuffix b i.rightDegree
    (nativeHochDeg31 i.inner.aPrefix+i.inner.middleDegree)

def nativeKellerMixedBarExteriorTotalRightInsertedUnary21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) (nativeKellerMixedBarExteriorRightExtraIndex21 b i) :=
  let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
  nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH
    (nativeKellerMixedInternalFaceFromB21 F iH.inner
      (nativeKellerMixedBarExteriorRightInsertedUnarySide21 (M:=M) b n i))

private theorem totalRightUnary_mem_interleave21 {X : Type*} (x : X) (xs ys : List X)
    (hx : x∈xs) : x ∈ nativeKellerOrderedInterleave21 xs ys := by
  induction xs generalizing ys with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons y xs ih =>
    cases ys with
    | nil => exact hx
    | cons z ys =>
      change x∈y::z::nativeKellerOrderedInterleave21 xs ys
      rcases List.mem_cons.mp hx with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.Mem.tail _ (List.Mem.tail _ (ih ys h))

theorem nativeKellerMixedBarExteriorTotalRightInsertedUnary_mem21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    nativeKellerMixedBarExteriorTotalRightInsertedUnary21 F a b n i ∈
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n-1) (nativeKellerMixedBarExteriorRightExtraIndex21 b i) := by
  let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
  let B := nativeKellerMixedBarExteriorRightInsertedUnarySide21 (M:=M) b n i
  let J := nativeKellerMixedInternalFaceFromB21 F iH.inner B
  have hB : B∈nativeKellerBarSideUnaryFaces21 M iH.inner.bSuffix
      (nativeHochDeg31 iH.inner.aPrefix+iH.inner.middleDegree) :=
    nativeKellerSideUnaryLast_mem21 M i.inner.bSuffix b i.rightDegree
      (nativeHochDeg31 i.inner.aPrefix+i.inner.middleDegree)
  have hJ : J∈nativeKellerMixedInternalFaces21 F iH.inner := by
    unfold nativeKellerMixedInternalFaces21
    apply List.mem_append.mpr
    right
    apply List.mem_cons.mpr
    right
    apply List.mem_append.mpr
    right
    exact totalRightUnary_mem_interleave21 J _ _ (List.mem_map.mpr ⟨B,hB,rfl⟩)
  change nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH J ∈
    nativeKellerMixedBarExteriorTotalFaces21 F a b (n-1) iH
  unfold nativeKellerMixedBarExteriorTotalFaces21
  apply List.mem_cons.mpr
  right
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  exact List.mem_map.mpr ⟨J,hJ,rfl⟩

theorem nativeKellerMixedBarExteriorTotalRightInsertedUnary_target21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    (nativeKellerMixedBarExteriorTotalRightInsertedUnary21 F a b n i).target.inner =
      nativeKellerMixedAppendLastB21 i.inner b (i.rightDegree+1) := by
  let put := fun v : NativeHochShape31 T b i.inner.cutB =>
    (⟨i.inner.cutA,i.inner.cutB,i.inner.aPrefix,i.inner.middleDegree,v⟩ :
      NativeGraphKellerIndex21 b i.leftEnd)
  exact congrArg put (nativeKellerSideUnaryLast_target21 M i.inner.bSuffix b i.rightDegree
    (nativeHochDeg31 i.inner.aPrefix+i.inner.middleDegree))

theorem nativeKellerMixedBarExteriorTotalRightNewOutsideD_extra_zero21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let f := nativeKellerMixedBarExteriorTotalRightD21 F a b (n-1) iH
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree
    nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
      (f.linear (s x))=0 := by
  intro iH f s
  have h : f.linear (s x)=0 := LinearMap.congr_fun
    (nativeKellerMixedBarExteriorRightNewOutsideD_extra_zero21 F a b i.inner i.leftDegree i.rightDegree) x
  exact (congrArg (nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree)
    h).trans (map_zero _)

#print axioms nativeKellerMixedBarExteriorTotalRightInsertedUnary_mem21
#print axioms nativeKellerMixedBarExteriorTotalRightInsertedUnary_target21
#print axioms nativeKellerMixedBarExteriorTotalRightNewOutsideD_extra_zero21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
