import HigherReconstruction.DiagonalKellerNativeHochBarSidePairSites21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalPureFacePartition21

/-! Locate a pure A merge by its actual side-pair occurrence number
in the original full Total face list. This is an ordered lookup,
not a search by the value of a face. In particular it is applicable
on each of the actual first-face targets in the nested D² roster. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem pureAInterleave_rightGet21 {X : Type*} (us ms : List X) (j : ℕ)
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

theorem nativeKellerMixedBarExteriorTotalFaces_ApairAt21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (j : ℕ)
    (J : NativeKellerSidePairSite21 i.inner.aPrefix)
    (h : (nativeKellerSidePairSites21 i.inner.aPrefix)[j]?=some J) :
    let U := nativeKellerMixedInternalFaceFromA21 F i.inner (nativeKellerSidePairFace21 L J 0)
    let f := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let lo := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i ::
      nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i
    (nativeKellerMixedBarExteriorTotalFaces21 F a b n i)[lo.length+(2*j+1)]?=some f := by
  intro U f lo
  let I := i.inner
  let liftA := nativeKellerMixedInternalFaceFromA21 F I
  let liftB := nativeKellerMixedInternalFaceFromB21 F I
  let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
  let au := (nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map liftA
  let am := (nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map liftA
  let pu := nativeKellerOrderedInterleave21 au am
  let phaseB := nativeHochDeg31 I.aPrefix+I.middleDegree
  let pv := nativeKellerOrderedInterleave21
    ((nativeKellerBarSideUnaryFaces21 M I.bSuffix phaseB).map liftB)
    ((nativeKellerBarSideMergeFaces21 M I.bSuffix phaseB).map liftB)
  let rest := (nativeKellerMixedLeftSeamFaces21 F I).map lift ++ [lift (nativeKellerMixedInternalFaceMiddleD21 F I)] ++
    (nativeKellerMixedRightSeamFaces21 F I).map lift ++ pv.map lift ++
    (nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i ++ [nativeKellerMixedBarExteriorTotalRightD21 F a b n i])
  have hm : am[j]?=some U := by
    change ((nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map liftA)[j]?=some U
    rw [←nativeKellerSidePairSites_faces21 L I.aPrefix 0,List.getElem?_map,List.getElem?_map,h,
      Option.map_some,Option.map_some]
  have hjm : j<am.length := (List.getElem?_eq_some_iff.mp hm).choose
  have hmCount : am.length=nativeHochLength31 I.aPrefix-1 := by
    change ((nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map liftA).length=_
    rw [List.length_map,nativeKellerBarSideMergeFaces_count21]
  have huCount : au.length=nativeHochLength31 I.aPrefix := by
    change ((nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map liftA).length=_
    rw [List.length_map,nativeKellerBarSideUnaryFaces_count21]
  have hju : j<au.length := by
    have hj' : j<nativeHochLength31 I.aPrefix-1 := hmCount ▸ hjm
    rw [huCount]
    omega
  have hPure : pu[2*j+1]?=some U := (pureAInterleave_rightGet21 au am j hju hjm).trans hm
  have hLift : (pu.map lift)[2*j+1]?=some f := by rw [List.getElem?_map,hPure,Option.map_some]
  have hb : 2*j+1<(pu.map lift).length := (List.getElem?_eq_some_iff.mp hLift).choose
  have hTotal : nativeKellerMixedBarExteriorTotalFaces21 F a b n i=lo++(pu.map lift++rest) := by
    have hPartition := nativeKellerMixedBarExteriorTotalFaces_pureAndSeamPartition21 F a b n i
    simpa only [rest,List.append_assoc] using hPartition
  rw [hTotal,List.getElem?_append_right (show lo.length≤lo.length+(2*j+1) by omega)]
  have hd : (lo.length+(2*j+1))-lo.length=2*j+1 := by omega
  rw [hd,List.getElem?_append_left hb]
  exact hLift

#print axioms nativeKellerMixedBarExteriorTotalFaces_ApairAt21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
