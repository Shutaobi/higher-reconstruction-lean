import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalAMergePhase21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftNilHorizontal21

/-! The actual nonempty left A sector in the same exterior total.
Each exterior-left list is its literal singleton, and both A merge
lists are the original phase-zero inner lists lifted to TotalD.
Their evaluated sum after and before the true left extra is the
original input. The A/P_F seam is a distinct sector. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalAMerge_phaseEval21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) {V : Type h} [AddMonoid V]
    (eval : NativeKellerMixedBarExteriorTotalFace21 F a b n i → V) :
    let am := (nativeKellerBarSideMergeFaces21 L i.inner.aPrefix 0).map (fun A =>
      nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromA21 F i.inner A))
    (am.map eval).sum = ((nativeKellerBarSideMergeFaces21 L i.inner.aPrefix i.leftDegree).map
      (fun A => eval (nativeKellerMixedBarExteriorTotalAFacePhase21 F a b n i A))).sum := by
  intro am
  have he := congrArg
    (fun l : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) => (l.map eval).sum)
    (nativeKellerMixedBarExteriorTotalAMergeFaces_phase21 F a b n i).symm
  exact he.trans (by rw [List.map_map])

theorem nativeKellerMixedBarExteriorTotalLeftNonemptyASector_extra21 {n : ℤ}
    {b₀ : T} {a₁ a₂ : S} (J₀ : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeGraphKellerIndexPrepend21 a₂ p J₀) j r=n)
    (x : NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a₂ p J₀) j r) :
    let I := nativeGraphKellerIndexPrepend21 a₂ p J₀
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,e⟩
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b I j r
    let merge := fun (d : ℤ) (k₀ : NativeKellerMixedBarExteriorIndex21 S T d) =>
      (nativeKellerBarSideMergeFaces21 L k₀.inner.aPrefix 0).map (fun A =>
        nativeKellerMixedBarExteriorTotalInteriorFace21 F a b d k₀
          (nativeKellerMixedInternalFaceFromA21 F k₀.inner A))
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorLeftExtraIndex21 a K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorLeftExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    (((nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n-1) iH ++ merge (n-1) iH).map evalAfter).sum)+
      (((nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i ++ merge n i).map evalBefore).sum)=
      nativeKellerMixedBarExteriorTotalPut21 F a b n i x := by
  intro I i iH s merge evalAfter evalBefore
  let J := iH.inner
  let fOld := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) J₀ j p r e
  let fNew := nativeKellerMixedBarExteriorTotalLeftInsertedOuter21 F a b n i
  let read : ∀ K : NativeGraphKellerIndex21 b₀ a,
      NativeKellerMixedBarExteriorCell21 F a b K 0 r →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b n :=
    fun K => nativeKellerMixedBarExteriorTotalRead21 F a b n K 0 r
  let keep := nativeKellerMixedBarExteriorTotalPut21 F a b n i
  let rawAfter := ((nativeKellerBarSideMergeFaces21 L J.aPrefix 0).map (fun A =>
    read (nativeKellerMixedInternalFaceFromA21 F J A).target
      (nativeKellerMixedBarExteriorAFace21 F a b J 0 r A (s x)))).sum
  let rawBefore := ((nativeKellerBarSideMergeFaces21 L I.aPrefix j).map (fun A =>
    let K := (nativeKellerMixedInternalFaceFromA21 F I A).target
    read (nativeGraphKellerIndexPrepend21 a j K)
      (nativeKellerMixedBarExteriorLeftExtra21 F a b K j r
        (nativeKellerMixedBarExteriorAFace21 F a b I j r A x)))).sum
  let dNew := nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a) I r (zero_add j)
  let rawNew := keep (dNew (s x))
  let rawOld := read (nativeGraphKellerIndexPrepend21 a (j+p) J₀)
    (nativeKellerMixedBarExteriorLeftExtra21 F a b J₀ (j+p) r
      (nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a₂) J₀ r (rfl : j+p=j+p) x))
  have hOldRoster : nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i=[fOld] :=
    nativeKellerMixedBarExteriorTotalLeftOuterFaces_prepend21 F a b (a₂:=a₂) J₀ j p r e
  have hNewRoster : nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n-1) iH=[fNew] :=
    nativeKellerMixedBarExteriorTotalLeftInsertedOuter_roster21 F a b n i
  have hAfter : ((merge (n-1) iH).map evalAfter).sum=rawAfter :=
    totalAMerge_phaseEval21 F a b (n-1) iH evalAfter
  have hBefore : ((merge n i).map evalBefore).sum=rawBefore :=
    totalAMerge_phaseEval21 F a b n i evalBefore
  have hNewUnit : dNew (s x)=x := by
    change (twist 0 (nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a) I r (zero_add j))) (s x)=x
    simp only [twist,if_pos (show (0 : ℤ)%2=0 by decide)]
    exact LinearMap.congr_fun (nativeKellerMixedBarExteriorLeftOuter_extra21 F a b I j r) x
  have hNew : evalAfter fNew=rawNew :=
    (nativeKellerMixedBarExteriorTotalLeftInsertedOuter_extra21 F a b n i x).trans (congrArg keep hNewUnit).symm
  have hOld : evalBefore fOld=rawOld := rfl
  have hSector : (rawNew+rawAfter)+(rawOld+rawBefore)=keep x :=
    nativeKellerMixedBarExteriorLeftNonemptyASector_cancel21 F a b J₀ j p r read keep x
  rw [hNewRoster,hOldRoster]
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  calc
    _ = (rawNew+rawAfter)+(rawOld+rawBefore) :=
      congrArg₂ (fun x y => x+y) (congrArg₂ (fun x y => x+y) hNew hAfter)
        (congrArg₂ (fun x y => x+y) hOld hBefore)
    _ = _ := hSector

#print axioms nativeKellerMixedBarExteriorTotalLeftNonemptyASector_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
