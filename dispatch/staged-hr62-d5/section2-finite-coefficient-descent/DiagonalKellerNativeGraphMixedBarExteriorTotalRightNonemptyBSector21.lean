import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightNewPairRead21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightNilHorizontal21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalBPhase21

/-! On the original nonempty B prefix, the complete B merge and
exterior-right sector of H_R gives the original input. The old
and new merge lists retain their native order. Inherited pairs
cancel, the one new last pair opposes the old exterior, and the
new exterior removes the inserted unit. P_F/B is a separate seam. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalRightPair_phaseEval21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    {V : Type h} [AddMonoid V] (eval : NativeKellerMixedBarExteriorTotalFace21 F a b n i → V) :
    let d := i.leftDegree+(nativeHochDeg31 i.inner.aPrefix+i.inner.middleDegree)
    ((nativeKellerMixedBarExteriorTotalBMergeFaces21 F a b n i).map eval).sum =
      ((nativeKellerSidePairSites21 i.inner.bSuffix).map (fun P =>
        eval (nativeKellerMixedBarExteriorTotalBFacePhase21 F a b n i (nativeKellerSidePairFace21 M P d)))).sum := by
  intro d
  rw [← nativeKellerMixedBarExteriorTotalBMergeFaces_phase21 F a b n i]
  change (((nativeKellerBarSideMergeFaces21 M i.inner.bSuffix d).map
    (nativeKellerMixedBarExteriorTotalBFacePhase21 F a b n i)).map eval).sum=_
  rw [← nativeKellerSidePairSites_faces21 M i.inner.bSuffix d]
  simp only [List.map_map]

theorem nativeKellerMixedBarExteriorTotalRightNonemptyBSector_extra21 {n : ℤ}
    {b₁ : T} {a₁ : S} (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeKellerMixedAppendLastB21 I b₀ p) j r=n)
    (x : NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b₀ p) j r) :
    let J := nativeKellerMixedAppendLastB21 I b₀ p
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,J,j,r,e⟩
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b J j r
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorRightExtraIndex21 b K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorRightExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    (((nativeKellerMixedBarExteriorTotalBMergeFaces21 F a b (n-1) iH ++
      nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b (n-1) iH).map evalAfter).sum)+
    (((nativeKellerMixedBarExteriorTotalBMergeFaces21 F a b n i ++
      nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i).map evalBefore).sum) =
      nativeKellerMixedBarExteriorTotalPut21 F a b n i x := by
  intro J i iH s evalAfter evalBefore
  let J' := iH.inner
  let d := j+(nativeHochDeg31 I.aPrefix+I.middleDegree)
  let read := fun K : NativeGraphKellerIndex21 b a₁ => nativeKellerMixedBarExteriorTotalRead21 F a b n K j 0
  let f₀ := nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I b₀ j p r e
  let f₁ := nativeKellerMixedBarExteriorTotalRightInsertedOuter21 F a b n i
  let q := nativeKellerMixedBarExteriorTotalPut21 F a b n i x
  let after := fun P : NativeKellerSidePairSite21 J'.bSuffix =>
    nativeKellerMixedBarExteriorRightPairRead21 F a b J' j d read P (s x)
  let before := fun P : NativeKellerSidePairSite21 J.bSuffix =>
    let old := nativeKellerMixedInternalFaceFromB21 F J (nativeKellerSidePairFace21 M P d)
    read (nativeKellerMixedAppendLastB21 old.target b r)
      (nativeKellerMixedBarExteriorRightExtra21 F a b old.target j r
        (nativeKellerMixedBarExteriorCarryInside21 F a b J old j r x))
  let u₁ := ((nativeKellerMixedBarExteriorTotalBMergeFaces21 F a b (n-1) iH).map evalAfter).sum
  let u₀ := ((nativeKellerMixedBarExteriorTotalBMergeFaces21 F a b n i).map evalBefore).sum
  let v₁ := ((nativeKellerSidePairSites21 J'.bSuffix).map after).sum
  let v₀ := ((nativeKellerSidePairSites21 J.bSuffix).map before).sum
  let fresh := nativeKellerSidePairAppendNew21 J.bSuffix b r
  let P := nativeKellerSideNestedLastPairSite21 (x:=b) (b₀:=b₀) I.bSuffix p r
  have hv₁ : u₁=v₁ := totalRightPair_phaseEval21 F a b (n-1) iH evalAfter
  have hv₀ : u₀=v₀ := totalRightPair_phaseEval21 F a b n i evalBefore
  have hPair : v₁+v₀=(fresh.map after).sum :=
    nativeKellerMixedBarExteriorRightInheritedPairSum_cancel21 F a b J j r read x
  have hFresh : fresh=[P] := nativeKellerSidePairAppendNew_nested21 (b₀:=b₀) I.bSuffix b p r
  have hNew : (fresh.map after).sum= -(evalBefore f₀) := by
    rw [hFresh]
    change after P+0= -(evalBefore f₀)
    exact (add_zero (after P)).trans
      (nativeKellerMixedBarExteriorTotalRightNewPair_read_extra21 F a b n I b₀ j p r x)
  have hu : u₁+u₀= -(evalBefore f₀) :=
    (congrArg₂ (fun x y => x+y) hv₁ hv₀).trans (hPair.trans hNew)
  have hOldOut : nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i=[f₀] :=
    nativeKellerMixedBarExteriorTotalRightOuterFaces_append21 F a b I b₀ j p r e
  have hNewOut : nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b (n-1) iH=[f₁] :=
    nativeKellerMixedBarExteriorTotalRightInsertedOuter_roster21 F a b n i
  have hUnit : evalAfter f₁=q :=
    nativeKellerMixedBarExteriorTotalRightInsertedOuter_extra21 F a b n i x
  rw [hNewOut,hOldOut]
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  change (u₁+evalAfter f₁)+(u₀+evalBefore f₀)=q
  calc
    _ = evalAfter f₁+((u₁+u₀)+evalBefore f₀) := by ac_rfl
    _ = q+ (-(evalBefore f₀)+evalBefore f₀) :=
      congrArg₂ (fun x y => x+y) hUnit (congrArg (fun y => y+evalBefore f₀) hu)
    _ = _ := by rw [neg_add_cancel,add_zero]

#print axioms nativeKellerMixedBarExteriorTotalRightNonemptyBSector_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
