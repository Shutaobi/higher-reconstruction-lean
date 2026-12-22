import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! The actual consecutive occurrences for the right-seam
Leibniz triple: after the unchanged original A region, the
middle unary, first B seam and first B unary occur in that
order. The following original B tail is retained verbatim. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalRightSeamLeibniz_firstInterleave21 {X : Type*} (w : X) (ws ms : List X) :
    ∃ ts, nativeKellerOrderedInterleave21 (w::ws) ms=w::ts := by
  cases ms with
  | nil => exact ⟨ws,rfl⟩
  | cons x xs => exact ⟨x::nativeKellerOrderedInterleave21 ws xs,rfl⟩

theorem nativeKellerMixedBarExteriorTotalInteriorFaces_rightSeamLeibniz_order21 {n : ℤ}
    {c a₁ : S} {b₀ b₁ b₂ : T}
    (vA : NativeHochShape31 S c a₁) (vB : NativeHochShape31 T b₀ b₁) (j m p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨c,b₂,vA,m,.cons (z:=b₂) p vB⟩ : NativeGraphKellerIndex21 b₀ a₁) j r=n) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,vA,m,.cons (z:=b₂) p vB⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,I,j,r,e⟩
    let liftA := nativeKellerMixedInternalFaceFromA21 F I
    let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    let left := nativeKellerOrderedInterleave21
      ((nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map liftA)
      (((nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map liftA)++nativeKellerMixedLeftSeamFaces21 F I)
    let V := nativeKellerMixedInternalFaceMiddleD21 F I
    let U := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA vB m p
    let W := nativeKellerMixedInternalFaceFromB21 F I
      (nativeKellerBarSideUnaryHead21 M (z:=b₂) vB (nativeHochDeg31 vA+m) p)
    ∃ ts : List (NativeKellerMixedInternalFace21 F I),
      nativeKellerMixedBarExteriorTotalInteriorFaces21 F a b n i =
        left.map lift ++ (lift V::lift U::lift W::ts.map lift) := by
  intro I i liftA lift left V U W
  let liftB := nativeKellerMixedInternalFaceFromB21 F I
  let d := nativeHochDeg31 vA+m
  let bu := (nativeKellerBarSideUnaryFaces21 M I.bSuffix d).map liftB
  let bm := (nativeKellerBarSideMergeFaces21 M I.bSuffix d).map liftB
  let tailU := ((nativeKellerBarSideUnaryFaces21 M vB (d+(p-1))).map
    (nativeKellerBarSideFacePrepend21 M (z:=b₂) p)).map liftB
  have hBU : bu=W::tailU := by
    change ((nativeKellerBarSideUnaryFaces21 M (.cons (z:=b₂) p vB) d).map liftB)=W::tailU
    rw [nativeKellerBarSideUnaryFaces_cons21,List.map_cons]
  have hS : nativeKellerMixedRightSeamFaces21 F I=[U] :=
    nativeKellerMixedRightSeamFaces_cons21 F (b₂:=b₂) vA vB m p
  obtain ⟨ts,hT⟩ := totalRightSeamLeibniz_firstInterleave21 W tailU bm
  have hB : nativeKellerOrderedInterleave21 bu bm=W::ts :=
    (congrArg (fun u => nativeKellerOrderedInterleave21 u bm) hBU).trans hT
  have h : nativeKellerMixedInternalFaces21 F I=left++(V::U::W::ts) := by
    change left++(V::(nativeKellerMixedRightSeamFaces21 F I++nativeKellerOrderedInterleave21 bu bm))=_
    calc
      _ = left++(V::([U]++nativeKellerOrderedInterleave21 bu bm)) :=
        congrArg (fun t => left++(V::(t++nativeKellerOrderedInterleave21 bu bm))) hS
      _ = left++(V::([U]++(W::ts))) := congrArg (fun t => left++(V::([U]++t))) hB
      _ = _ := rfl
  refine ⟨ts,?_⟩
  simpa only [List.map_append,List.map_cons] using congrArg (List.map lift) h

#print axioms nativeKellerMixedBarExteriorTotalInteriorFaces_rightSeamLeibniz_order21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
