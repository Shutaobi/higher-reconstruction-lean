import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! On the actual two-head A prefix, the head A unary and head
A merge are consecutive first occurrences of the ordered interior
face list. No other occurrence is removed, including equal-valued
faces in its tail. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalFirstAMerge_interleave21 {X : Type*} (u v : X)
    (us vs zs : List X) :
    nativeKellerOrderedInterleave21 (u::us) (v::vs)++zs=
      u::v::(nativeKellerOrderedInterleave21 us vs++zs) := rfl

theorem nativeKellerMixedBarExteriorTotalInteriorFaces_firstAUnaryMerge21
    {n : ℤ} {b₀ : T} {a₁ a₂ a₃ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p q r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeGraphKellerIndexPrepend21 a₃ p (nativeGraphKellerIndexPrepend21 a₂ q I)) j r=n) :
    let J := nativeGraphKellerIndexPrepend21 a₂ q I
    let K := nativeGraphKellerIndexPrepend21 a₃ p J
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₃,K,j,r,e⟩
    let U := nativeKellerMixedInternalFaceFromA21 F K (nativeKellerBarSideUnaryHead21 L (z:=a₃) J.aPrefix 0 p)
    let W := nativeKellerMixedInternalFaceFromA21 F K
      (nativeKellerBarSideMergeHead21 L (a₁:=a₂) (a₂:=a₃) I.aPrefix 0 p q)
    let fU := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let fM := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i W
    let faces := nativeKellerMixedBarExteriorTotalInteriorFaces21 F a b n i
    faces=fU::fM::faces.tail.tail := by
  intro J K i U W fU fM faces
  let liftA := nativeKellerMixedInternalFaceFromA21 F K
  let liftB := nativeKellerMixedInternalFaceFromB21 F K
  let au := (nativeKellerBarSideUnaryFaces21 L K.aPrefix 0).map liftA
  let ax := ((nativeKellerBarSideMergeFaces21 L K.aPrefix 0).map liftA)++nativeKellerMixedLeftSeamFaces21 F K
  let d := nativeHochDeg31 K.aPrefix+K.middleDegree
  let bu := (nativeKellerBarSideUnaryFaces21 M K.bSuffix d).map liftB
  let bm := (nativeKellerBarSideMergeFaces21 M K.bSuffix d).map liftB
  let rest := nativeKellerMixedInternalFaceMiddleD21 F K ::
    (nativeKellerMixedRightSeamFaces21 F K++nativeKellerOrderedInterleave21 bu bm)
  let auTail := ((nativeKellerBarSideUnaryFaces21 L J.aPrefix (0+(p-1))).map
    (nativeKellerBarSideFacePrepend21 L (z:=a₃) p)).map liftA
  let axTail := (((nativeKellerBarSideMergeFaces21 L J.aPrefix (0+(p-1))).map
    (nativeKellerBarSideFacePrepend21 L (z:=a₃) p)).map liftA)++nativeKellerMixedLeftSeamFaces21 F K
  have hAU : au=U::auTail := by
    change ((nativeKellerBarSideUnaryFaces21 L (.cons (z:=a₃) p J.aPrefix) 0).map liftA)=U::auTail
    rw [nativeKellerBarSideUnaryFaces_cons21,List.map_cons]
  have hLeading : nativeKellerBarSideLeadingPair21 L (z:=a₃) J.aPrefix 0 p =
      [nativeKellerBarSideMergeHead21 L (a₁:=a₂) (a₂:=a₃) I.aPrefix 0 p q] := rfl
  have hAM : ax=W::axTail := by
    change ((nativeKellerBarSideMergeFaces21 L (.cons (z:=a₃) p J.aPrefix) 0).map liftA)++
      nativeKellerMixedLeftSeamFaces21 F K=W::axTail
    simp only [nativeKellerBarSideMergeFaces_cons21,hLeading,List.cons_append,List.nil_append,List.map_cons]
    rfl
  let ts := nativeKellerOrderedInterleave21 auTail axTail++rest
  have hInner : nativeKellerMixedInternalFaces21 F K=U::W::ts := by
    change nativeKellerOrderedInterleave21 au ax++rest=U::W::ts
    calc
      _ = nativeKellerOrderedInterleave21 (U::auTail) (W::axTail)++rest :=
        congrArg₂ (fun xs ys => nativeKellerOrderedInterleave21 xs ys++rest) hAU hAM
      _ = _ := totalFirstAMerge_interleave21 U W auTail axTail rest
  let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
  have h : faces=fU::fM::(ts.map lift) := congrArg (fun fs => fs.map lift) hInner
  exact h.trans (congrArg (fun t => fU::fM::t) (congrArg (fun fs => fs.tail.tail) h).symm)

#print axioms nativeKellerMixedBarExteriorTotalInteriorFaces_firstAUnaryMerge21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
