import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! Position-preserving split of the original full face list into the
two exterior ends, the two pure interleavings, and the three middle
regions. In the old A interleave only the left seam is peeled off;
the pure A order is not changed. This gives genuine provenance
regions for the nested D² roster rather than tests on face values. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalPurePartition_interleave21 {X : Type*}
    (us ms es : List X) (h : us.length≤ms.length+1) :
    nativeKellerOrderedInterleave21 us (ms++es)=nativeKellerOrderedInterleave21 us ms++es := by
  induction us generalizing ms with
  | nil => rfl
  | cons u us ih =>
    cases ms with
    | nil =>
      have hu : us=[] := by
        cases us with
        | nil => rfl
        | cons q qs =>
          simp only [List.length_cons,List.length_nil] at h
          omega
      subst us
      cases es <;> rfl
    | cons m ms =>
      have h' : us.length≤ms.length+1 := by
        simp only [List.length_cons] at h
        omega
      change u::m::nativeKellerOrderedInterleave21 us (ms++es) =
        u::m::(nativeKellerOrderedInterleave21 us ms++es)
      exact congrArg (fun ls => u::m::ls) (ih ms h')

theorem nativeKellerMixedBarExteriorTotalFaces_pureAndSeamPartition21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    let I := i.inner
    let liftA := nativeKellerMixedInternalFaceFromA21 F I
    let liftB := nativeKellerMixedInternalFaceFromB21 F I
    let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    let au := (nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map liftA
    let am := (nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map liftA
    let sourceA := nativeKellerOrderedInterleave21 au am
    let phaseB := nativeHochDeg31 I.aPrefix+I.middleDegree
    let bu := (nativeKellerBarSideUnaryFaces21 M I.bSuffix phaseB).map liftB
    let bm := (nativeKellerBarSideMergeFaces21 M I.bSuffix phaseB).map liftB
    let sourceB := nativeKellerOrderedInterleave21 bu bm
    let seamA := nativeKellerMixedLeftSeamFaces21 F I
    let seamB := nativeKellerMixedRightSeamFaces21 F I
    let P := nativeKellerMixedInternalFaceMiddleD21 F I
    let left := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i ::
      nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i
    let right := nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i ++
      [nativeKellerMixedBarExteriorTotalRightD21 F a b n i]
    nativeKellerMixedBarExteriorTotalFaces21 F a b n i =
      left ++ sourceA.map lift ++ seamA.map lift ++ [lift P] ++ seamB.map lift ++ sourceB.map lift ++ right := by
  intro I liftA liftB lift au am sourceA phaseB bu bm sourceB seamA seamB P left right
  have hu : au.length=nativeHochLength31 I.aPrefix := by
    change ((nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map liftA).length=_
    rw [List.length_map,nativeKellerBarSideUnaryFaces_count21]
  have hm : am.length=nativeHochLength31 I.aPrefix-1 := by
    change ((nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map liftA).length=_
    rw [List.length_map,nativeKellerBarSideMergeFaces_count21]
  have hle : au.length≤am.length+1 := by
    rw [hu,hm]
    omega
  have hInner : nativeKellerMixedInternalFaces21 F I =
      (sourceA++seamA)++(P::(seamB++sourceB)) := by
    change nativeKellerOrderedInterleave21 au (am++seamA)++(P::(seamB++sourceB))=_
    exact congrArg (fun fs => fs++(P::(seamB++sourceB))) (totalPurePartition_interleave21 au am seamA hle)
  let inside := nativeKellerMixedBarExteriorTotalInteriorFaces21 F a b n i
  have hLift : inside=(sourceA.map lift++seamA.map lift)++(lift P::(seamB.map lift++sourceB.map lift)) := by
    simpa only [List.map_append,List.map_cons] using congrArg (List.map lift) hInner
  calc
    nativeKellerMixedBarExteriorTotalFaces21 F a b n i = left++(inside++right) := by
      simp only [nativeKellerMixedBarExteriorTotalFaces21,left,inside,right,List.cons_append,List.append_assoc]
    _ = left++(((sourceA.map lift++seamA.map lift)++(lift P::(seamB.map lift++sourceB.map lift)))++right) :=
      congrArg (fun fs => left++(fs++right)) hLift
    _ = _ := by simp only [List.append_assoc,List.cons_append,List.nil_append]

#print axioms nativeKellerMixedBarExteriorTotalFaces_pureAndSeamPartition21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
