import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! In every original cell, including after either graph action and
when either side is empty, the middle unary occupies a fixed position.
The actual left and right exterior and all unselected inside faces
are the prefixes and suffixes of this exact split. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalFaces_middleUnary_order21
    (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    let V := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
      (nativeKellerMixedInternalFaceMiddleD21 F i.inner)
    ∃ pre post : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i),
      pre.length=(nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i).length+
        2*nativeHochLength31 i.inner.aPrefix+1 ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b n i=pre++(V::post) := by
  intro V
  let I := i.inner
  let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
  let liftA := nativeKellerMixedInternalFaceFromA21 F I
  let liftB := nativeKellerMixedInternalFaceFromB21 F I
  let ua := (nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map liftA
  let ma := (nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map liftA
  let left := nativeKellerOrderedInterleave21 ua (ma++nativeKellerMixedLeftSeamFaces21 F I)
  let phaseB := nativeHochDeg31 I.aPrefix+I.middleDegree
  let ub := (nativeKellerBarSideUnaryFaces21 M I.bSuffix phaseB).map liftB
  let mb := (nativeKellerBarSideMergeFaces21 M I.bSuffix phaseB).map liftB
  let right := nativeKellerMixedRightSeamFaces21 F I++nativeKellerOrderedInterleave21 ub mb
  let exL := nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i
  let lo := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i::exL
  let ro := nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i++
    [nativeKellerMixedBarExteriorTotalRightD21 F a b n i]
  have hl : left.length=2*nativeHochLength31 I.aPrefix := by
    change (nativeKellerOrderedInterleave21
      ((nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map liftA)
      (((nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map liftA)++
        nativeKellerMixedLeftSeamFaces21 F I)).length=_
    simp only [nativeKellerOrderedInterleave_length21,List.length_map,List.length_append,
      nativeKellerBarSideUnaryFaces_count21,nativeKellerBarSideMergeFaces_count21,
      nativeKellerMixedLeftSeamFaces_count21]
    split
    · omega
    · omega
  have hI : nativeKellerMixedInternalFaces21 F I =
      left++(nativeKellerMixedInternalFaceMiddleD21 F I::right) := rfl
  have hInside : nativeKellerMixedBarExteriorTotalInteriorFaces21 F a b n i =
      left.map lift++(V::right.map lift) := by
    simpa only [List.map_append,List.map_cons] using congrArg (List.map lift) hI
  refine ⟨lo++left.map lift,right.map lift++ro,?_,?_⟩
  · change ((nativeKellerMixedBarExteriorTotalLeftD21 F a b n i::exL)++
      left.map lift).length=exL.length+2*nativeHochLength31 I.aPrefix+1
    simp only [List.length_append,List.length_cons,List.length_map,hl]
    omega
  · calc
      nativeKellerMixedBarExteriorTotalFaces21 F a b n i =
          lo++(nativeKellerMixedBarExteriorTotalInteriorFaces21 F a b n i++ro) := by
        simp only [nativeKellerMixedBarExteriorTotalFaces21,lo,exL,ro,List.cons_append,List.append_assoc]
      _ = lo++((left.map lift++(V::right.map lift))++ro) :=
        congrArg (fun fs => lo++(fs++ro)) hInside
      _ = _ := by simp only [List.append_assoc,List.cons_append]

#print axioms nativeKellerMixedBarExteriorTotalFaces_middleUnary_order21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
