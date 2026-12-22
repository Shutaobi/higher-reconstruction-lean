import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightSeamLeibnizOccurrence21

/-! The right incident window inside the actual full exterior face
list, with its original centre recalculated for this index. It
can also be applied at a successor with a shifted middle or B grade. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalFaces_rightSeamLeibniz_window21
    {n : ℤ} {c a₁ : S} {b₀ b₁ b₂ : T}
    (vA : NativeHochShape31 S c a₁) (vB : NativeHochShape31 T b₀ b₁) (j m p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨c,b₂,vA,m,.cons (z:=b₂) p vB⟩ : NativeGraphKellerIndex21 b₀ a₁) j r=n) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,vA,m,.cons (z:=b₂) p vB⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,I,j,r,e⟩
    let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    let V := nativeKellerMixedInternalFaceMiddleD21 F I
    let H := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA vB m p
    let U := nativeKellerMixedInternalFaceFromB21 F I
      (nativeKellerBarSideUnaryHead21 M (z:=b₂) vB (nativeHochDeg31 vA+m) p)
    ∃ pre post : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i),
      pre.length=(nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i).length+
        2*nativeHochLength31 I.aPrefix+1 ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b n i=pre++(lift V::lift H::lift U::post) := by
  intro I i lift V H U
  let liftA := nativeKellerMixedInternalFaceFromA21 F I
  let left := nativeKellerOrderedInterleave21
    ((nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map liftA)
    (((nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map liftA)++nativeKellerMixedLeftSeamFaces21 F I)
  let exL := nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i
  let lo := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i :: exL
  let ro := nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i ++
    [nativeKellerMixedBarExteriorTotalRightD21 F a b n i]
  let inside := nativeKellerMixedBarExteriorTotalInteriorFaces21 F a b n i
  obtain ⟨ts,ht⟩ := nativeKellerMixedBarExteriorTotalInteriorFaces_rightSeamLeibniz_order21
    F a b (b₂:=b₂) vA vB j m p r e
  have hInside : inside=left.map lift++(lift V::lift H::lift U::ts.map lift) := ht
  have hl : left.length=2*nativeHochLength31 I.aPrefix := by
    simp only [left,nativeKellerOrderedInterleave_length21,List.length_map,List.length_append,
      nativeKellerBarSideUnaryFaces_count21,nativeKellerBarSideMergeFaces_count21,
      nativeKellerMixedLeftSeamFaces_count21]
    split
    · omega
    · omega
  refine ⟨lo++left.map lift,ts.map lift++ro,?_,?_⟩
  · change ((nativeKellerMixedBarExteriorTotalLeftD21 F a b n i::exL)++
      left.map lift).length=exL.length+2*nativeHochLength31 I.aPrefix+1
    simp only [List.length_append,List.length_cons,List.length_map,hl]
    omega
  · calc
      nativeKellerMixedBarExteriorTotalFaces21 F a b n i = lo++(inside++ro) := by
        simp only [nativeKellerMixedBarExteriorTotalFaces21,lo,exL,inside,ro,List.cons_append,List.append_assoc]
      _ = lo++((left.map lift++(lift V::lift H::lift U::ts.map lift))++ro) :=
        congrArg (fun ls => lo++(ls++ro)) hInside
      _ = _ := by simp only [List.append_assoc,List.cons_append]

#print axioms nativeKellerMixedBarExteriorTotalFaces_rightSeamLeibniz_window21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
