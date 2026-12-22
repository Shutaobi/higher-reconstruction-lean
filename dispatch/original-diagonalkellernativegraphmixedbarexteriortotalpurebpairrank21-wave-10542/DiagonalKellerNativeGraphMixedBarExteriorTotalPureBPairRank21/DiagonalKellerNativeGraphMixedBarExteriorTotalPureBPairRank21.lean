import HigherReconstruction.DiagonalKellerNativeHochBarSidePairSites21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalPureFacePartition21

/-! An occurrence at index j in the literal B-side pair list appears
at index length(before B)+2*j+1 of the actual graded Total face list.
The whole A region, the P unary and both seams precede the pure B
interleave; the B phase is suspended deg(A)+deg(P), not zero. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorTotalBeforePureB21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
  let I := i.inner
  let liftA := nativeKellerMixedInternalFaceFromA21 F I
  let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
  let aa := nativeKellerOrderedInterleave21
    ((nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map liftA)
    ((nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map liftA)
  let left := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i ::
    nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i
  left ++ aa.map lift ++ (nativeKellerMixedLeftSeamFaces21 F I).map lift ++
    [lift (nativeKellerMixedInternalFaceMiddleD21 F I)] ++ (nativeKellerMixedRightSeamFaces21 F I).map lift

theorem nativeKellerMixedBarExteriorTotalFaces_splitPureB21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    let I := i.inner
    let liftB := nativeKellerMixedInternalFaceFromB21 F I
    let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    let d := nativeHochDeg31 I.aPrefix+I.middleDegree
    let bb := nativeKellerOrderedInterleave21
      ((nativeKellerBarSideUnaryFaces21 M I.bSuffix d).map liftB)
      ((nativeKellerBarSideMergeFaces21 M I.bSuffix d).map liftB)
    let right := nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i ++
      [nativeKellerMixedBarExteriorTotalRightD21 F a b n i]
    nativeKellerMixedBarExteriorTotalFaces21 F a b n i =
      nativeKellerMixedBarExteriorTotalBeforePureB21 F a b n i ++ (bb.map lift ++ right) := by
  intro I liftB lift d bb right
  simpa only [nativeKellerMixedBarExteriorTotalBeforePureB21,List.append_assoc] using
    (nativeKellerMixedBarExteriorTotalFaces_pureAndSeamPartition21 F a b n i)

private theorem nativeTotalBPair_interleaveGet21 {X : Type*} (us ms : List X) (j : ℕ)
    (hu : j<us.length) (hm : j<ms.length) :
    (nativeKellerOrderedInterleave21 us ms)[2*j+1]?=ms[j]? := by
  induction j generalizing us ms with
  | zero =>
    cases us with
    | nil => simp at hu
    | cons u us =>
      cases ms with
      | nil => simp at hm
      | cons m ms => rfl
  | succ j ih =>
    cases us with
    | nil => simp at hu
    | cons u us =>
      cases ms with
      | nil => simp at hm
      | cons m ms =>
        have hu' : j<us.length := by
          simp only [List.length_cons] at hu
          omega
        have hm' : j<ms.length := by
          simp only [List.length_cons] at hm
          omega
        have e : 2*(j+1)+1=(2*j+1)+1+1 := by omega
        change (u::m::nativeKellerOrderedInterleave21 us ms)[2*(j+1)+1]?=(m::ms)[j+1]?
        simpa only [e,List.getElem?_cons_succ] using ih us ms hu' hm'

theorem nativeKellerMixedBarExteriorTotalFaces_BpairAt21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (j : ℕ)
    (J : NativeKellerSidePairSite21 i.inner.bSuffix)
    (h : (nativeKellerSidePairSites21 i.inner.bSuffix)[j]?=some J) :
    let d := nativeHochDeg31 i.inner.aPrefix+i.inner.middleDegree
    let U := nativeKellerMixedInternalFaceFromB21 F i.inner (nativeKellerSidePairFace21 M J d)
    let f := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let beforeB := nativeKellerMixedBarExteriorTotalBeforePureB21 F a b n i
    (nativeKellerMixedBarExteriorTotalFaces21 F a b n i)[beforeB.length+(2*j+1)]?=some f := by
  intro d U f beforeB
  let I := i.inner
  let liftB := nativeKellerMixedInternalFaceFromB21 F I
  let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
  let bu := (nativeKellerBarSideUnaryFaces21 M I.bSuffix d).map liftB
  let bm := (nativeKellerBarSideMergeFaces21 M I.bSuffix d).map liftB
  let pv := nativeKellerOrderedInterleave21 bu bm
  let right := nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i ++
    [nativeKellerMixedBarExteriorTotalRightD21 F a b n i]
  have hm : bm[j]?=some U := by
    change ((nativeKellerBarSideMergeFaces21 M I.bSuffix d).map liftB)[j]?=some U
    rw [←nativeKellerSidePairSites_faces21 M I.bSuffix d,List.getElem?_map,List.getElem?_map,h,
      Option.map_some,Option.map_some]
  have hjm : j<bm.length := (List.getElem?_eq_some_iff.mp hm).choose
  have hmCount : bm.length=nativeHochLength31 I.bSuffix-1 := by
    change ((nativeKellerBarSideMergeFaces21 M I.bSuffix d).map liftB).length=_
    rw [List.length_map,nativeKellerBarSideMergeFaces_count21]
  have huCount : bu.length=nativeHochLength31 I.bSuffix := by
    change ((nativeKellerBarSideUnaryFaces21 M I.bSuffix d).map liftB).length=_
    rw [List.length_map,nativeKellerBarSideUnaryFaces_count21]
  have hju : j<bu.length := by
    have hj' : j<nativeHochLength31 I.bSuffix-1 := hmCount ▸ hjm
    rw [huCount]
    omega
  have hPure : pv[2*j+1]?=some U := (nativeTotalBPair_interleaveGet21 bu bm j hju hjm).trans hm
  have hLift : (pv.map lift)[2*j+1]?=some f := by rw [List.getElem?_map,hPure,Option.map_some]
  have hb : 2*j+1<(pv.map lift).length := (List.getElem?_eq_some_iff.mp hLift).choose
  have hTotal : nativeKellerMixedBarExteriorTotalFaces21 F a b n i=beforeB++(pv.map lift++right) :=
    nativeKellerMixedBarExteriorTotalFaces_splitPureB21 F a b n i
  rw [hTotal,List.getElem?_append_right (show beforeB.length≤beforeB.length+(2*j+1) by omega)]
  have hd : (beforeB.length+(2*j+1))-beforeB.length=2*j+1 := by omega
  rw [hd,List.getElem?_append_left hb]
  exact hLift

#print axioms nativeKellerMixedBarExteriorTotalBeforePureB21
#print axioms nativeKellerMixedBarExteriorTotalFaces_splitPureB21
#print axioms nativeKellerMixedBarExteriorTotalFaces_BpairAt21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
