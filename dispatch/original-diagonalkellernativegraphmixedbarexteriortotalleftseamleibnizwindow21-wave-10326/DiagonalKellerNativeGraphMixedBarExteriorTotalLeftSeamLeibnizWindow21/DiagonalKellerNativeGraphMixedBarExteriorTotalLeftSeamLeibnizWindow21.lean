import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftSeamLeibnizOccurrence21

/-! Package the verified original left window with its exact rank.
For a successor whose original A shape has the given append view,
the middle entry of this window is also the sole member of its
actual left seam list. Transfer by the given shape equality, not by
assuming the two dependent carriers are definitionally equal. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalFaces_leftSeamLeibniz_window21
    {n : ℤ} {a₀ a₁ a₂ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,vB⟩ :
        NativeGraphKellerIndex21 b₀ a₂) j r=n) :
    let I : NativeGraphKellerIndex21 b₀ a₂ :=
      ⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,vB⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,e⟩
    let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    let U := nativeKellerMixedInternalFaceFromA21 F I (nativeKellerSideUnaryLast21 L vA a₀ p 0)
    let H := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p m
    let V := nativeKellerMixedInternalFaceMiddleD21 F I
    ∃ pre post : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i),
      pre.length=(nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i).length+
        2*(nativeHochLength31 I.aPrefix-1)+1 ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b n i=pre++(lift U::lift H::lift V::post) := by
  intro I i lift U H V
  let phaseB := nativeHochDeg31 I.aPrefix+I.middleDegree
  let right := nativeKellerMixedRightSeamFaces21 F I ++ nativeKellerOrderedInterleave21
    ((nativeKellerBarSideUnaryFaces21 M I.bSuffix phaseB).map (nativeKellerMixedInternalFaceFromB21 F I))
    ((nativeKellerBarSideMergeFaces21 M I.bSuffix phaseB).map (nativeKellerMixedInternalFaceFromB21 F I))
  let exL := nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i
  let ro := nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i ++
    [nativeKellerMixedBarExteriorTotalRightD21 F a b n i]
  obtain ⟨ps,hp,hw⟩ :=
    nativeKellerMixedBarExteriorTotalFaces_leftSeamLeibniz_order21 F a b (a₀:=a₀) vA vB j p m r e
  refine ⟨(nativeKellerMixedBarExteriorTotalLeftD21 F a b n i::exL)++ps.map lift,right.map lift++ro,?_,hw⟩
  change ((nativeKellerMixedBarExteriorTotalLeftD21 F a b n i::exL)++
    ps.map lift).length=exL.length+2*(nativeHochLength31 I.aPrefix-1)+1
  have hp' : ps.length=2*(nativeHochLength31 I.aPrefix-1) := hp
  calc
    _ = (exL.length+1)+ps.length := by simp only [List.length_append,List.length_cons,List.length_map]
    _ = (exL.length+1)+2*(nativeHochLength31 I.aPrefix-1) :=
      congrArg (fun q : ℕ => (exL.length+1)+q) hp'
    _ = _ := Nat.add_right_comm _ _ _

theorem nativeKellerMixedBarExteriorTotalFaces_leftSeamSlot_ofAppend21
    {n : ℤ} {a₀ a₁ a₂ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁)
    (s : NativeHochShape31 S a₀ a₂) (j p m r : ℤ)
    (hShape : s=nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)))
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨a₀,b₁,s,m,vB⟩ : NativeGraphKellerIndex21 b₀ a₂) j r=n) :
    let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₁,s,m,vB⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,e⟩
    let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    ∃ (g : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
      (pre post : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i)),
      (nativeKellerMixedLeftSeamFaces21 F I).map lift=[g] ∧
      pre.length=(nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i).length+
        2*(nativeHochLength31 I.aPrefix-1)+2 ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b n i=pre++(g::post) := by
  subst s
  intro I i lift
  let U := nativeKellerMixedInternalFaceFromA21 F I (nativeKellerSideUnaryLast21 L vA a₀ p 0)
  let H := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p m
  let V := nativeKellerMixedInternalFaceMiddleD21 F I
  obtain ⟨pre,post,hp,hw⟩ :=
    nativeKellerMixedBarExteriorTotalFaces_leftSeamLeibniz_window21 F a b (a₀:=a₀) vA vB j p m r e
  have hRaw : nativeKellerMixedLeftSeamFaces21 F I=[H] :=
    nativeKellerMixedLeftSeamFaces_append21 F (a₀:=a₀) vA vB p m
  have hMap : (nativeKellerMixedLeftSeamFaces21 F I).map lift=[lift H] := by
    simpa only [List.map_cons,List.map_nil] using congrArg (List.map lift) hRaw
  refine ⟨lift H,pre++[lift U],lift V::post,hMap,?_,?_⟩
  · let q := (nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i).length+
      2*(nativeHochLength31 I.aPrefix-1)
    have hp' : pre.length=q+1 := hp
    calc
      _ = pre.length+1 := by rw [List.length_append,List.length_singleton]
      _ = (q+1)+1 := congrArg (fun z : ℕ => z+1) hp'
      _ = _ := Nat.add_assoc q 1 1
  · calc
      _ = pre++(lift U::lift H::lift V::post) := hw
      _ = _ := by rw [List.append_assoc,List.cons_append,List.nil_append]

#print axioms nativeKellerMixedBarExteriorTotalFaces_leftSeamLeibniz_window21
#print axioms nativeKellerMixedBarExteriorTotalFaces_leftSeamSlot_ofAppend21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
