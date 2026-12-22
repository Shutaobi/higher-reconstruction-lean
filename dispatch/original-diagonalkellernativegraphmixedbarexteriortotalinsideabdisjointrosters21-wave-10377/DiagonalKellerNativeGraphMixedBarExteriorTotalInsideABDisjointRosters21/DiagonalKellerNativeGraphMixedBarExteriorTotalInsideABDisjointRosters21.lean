import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeHochBarSideAddPhase21

/-! Actual disjoint A/B successor schedules. On the successor of a
pure A unary or merge, both original B lists retain their occurrences
and advance their phase by one. On the successor of pure B the A
lists and their old phase zero are unchanged. No seam is among these
four rosters. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalInsideAB_BafterA_rosters21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (A : NativeKellerBarSideFace21 L i.inner.aPrefix) :
    let I := i.inner
    let fA := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
      (nativeKellerMixedInternalFaceFromA21 F I A)
    let J := fA.target.inner
    let d := nativeHochDeg31 I.aPrefix+I.middleDegree
    let d' := nativeHochDeg31 J.aPrefix+J.middleDegree
    let lift := fun B : NativeKellerBarSideFace21 M J.bSuffix =>
      nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fA.target
        (nativeKellerMixedInternalFaceFromB21 F J B)
    let shift := fun B : NativeKellerBarSideFace21 M I.bSuffix =>
      lift (nativeKellerBarSideFaceTwist21 M 1 B)
    ((nativeKellerBarSideUnaryFaces21 M J.bSuffix d').map lift =
      (nativeKellerBarSideUnaryFaces21 M I.bSuffix d).map shift) ∧
    ((nativeKellerBarSideMergeFaces21 M J.bSuffix d').map lift =
      (nativeKellerBarSideMergeFaces21 M I.bSuffix d).map shift) := by
  intro I fA J d d' lift shift
  have hd : d'=1+d := by
    change nativeHochDeg31 A.target+I.middleDegree=1+(nativeHochDeg31 I.aPrefix+I.middleDegree)
    rw [A.rises]
    abel
  have hU : nativeKellerBarSideUnaryFaces21 M J.bSuffix d' =
      (nativeKellerBarSideUnaryFaces21 M I.bSuffix d).map (nativeKellerBarSideFaceTwist21 M 1) :=
    (congrArg (nativeKellerBarSideUnaryFaces21 M I.bSuffix) hd).trans
      (nativeKellerBarSideUnaryFaces_addPhase21 M I.bSuffix 1 d)
  have hM : nativeKellerBarSideMergeFaces21 M J.bSuffix d' =
      (nativeKellerBarSideMergeFaces21 M I.bSuffix d).map (nativeKellerBarSideFaceTwist21 M 1) :=
    (congrArg (nativeKellerBarSideMergeFaces21 M I.bSuffix) hd).trans
      (nativeKellerBarSideMergeFaces_addPhase21 M I.bSuffix 1 d)
  exact ⟨(congrArg (List.map lift) hU).trans List.map_map,
    (congrArg (List.map lift) hM).trans List.map_map⟩

theorem nativeKellerMixedBarExteriorTotalInsideAB_AafterB_rosters21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (B : NativeKellerBarSideFace21 M i.inner.bSuffix) :
    let I := i.inner
    let fB := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
      (nativeKellerMixedInternalFaceFromB21 F I B)
    let J := fB.target.inner
    let lift := fun A : NativeKellerBarSideFace21 L J.aPrefix =>
      nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fB.target
        (nativeKellerMixedInternalFaceFromA21 F J A)
    ((nativeKellerBarSideUnaryFaces21 L J.aPrefix 0).map lift =
      (nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map lift) ∧
    ((nativeKellerBarSideMergeFaces21 L J.aPrefix 0).map lift =
      (nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map lift) := by
  intro I fB J lift
  exact ⟨rfl,rfl⟩

#print axioms nativeKellerMixedBarExteriorTotalInsideAB_BafterA_rosters21
#print axioms nativeKellerMixedBarExteriorTotalInsideAB_AafterB_rosters21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
