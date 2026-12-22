import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedPureBMergeCompare21
import HigherReconstruction.DiagonalKellerLiteralWalkRawPurePairFullDrop21
import HigherReconstruction.DiagonalKellerLiteralWalkPurePairOrdinal21

/-! The complete ordered pure B merge roster on the same mixed
coefficient row. The processed prefix starts with A and the one
actual P_F letter, and advances over the actual original B word.
The very last following is not one of the compared merges. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

private theorem nativeKellerPairBTupleSplit21 {a b c : T}
    (v : NativeHochShape31 T b c) (w : NativeHochShape31 T a b) :
    ∀ x : nativeHochTuple31 M (nativeHochShapeAppend31 v w),
      ∃ (y : nativeHochTuple31 M v) (z : nativeHochTuple31 M w),
        nativeHochTupleAppend31 (L:=M) v w y z=x := by
  induction v with
  | nil =>
    intro x
    exact ⟨PUnit.unit,x,rfl⟩
  | @cons b c p v ih =>
    intro x
    change (M.hom b c).X p × nativeHochTuple31 M (nativeHochShapeAppend31 v w) at x
    rcases x with ⟨a,x⟩
    obtain ⟨y,z,e⟩ := ih x
    exact ⟨(a,y),z,congrArg (fun x' => (a,x')) e⟩

private theorem nativeKellerPairRightFill_length21 {a b : T}
    (v : NativeHochShape31 T a b) : ∀ x : nativeHochTuple31 M v,
      nativeHochLength31 (nativeHochShapeOf31 ((nativeHochFill31 M v x).map (right F))) =
        nativeHochLength31 v := by
  induction v with
  | nil =>
    intro x
    rfl
  | cons p v ih =>
    intro x
    exact congrArg (·+1) (ih x.2)

private theorem nativeKellerRawBPairRows_congr21 {a b c : S ⊕ T} {r n : ℤ}
    (f : TermsAt (glue F) r) (p p' : Walk (glue F) b c) (v v' : Walk (glue F) a b)
    (h : p.deg+v.deg+r+1=n) (h' : p'.deg+v'.deg+r+1=n) (Ep : p=p') (Ev : v=v') :
    rawKellerWalkPurePairRows21 f p v h = rawKellerWalkPurePairRows21 f p' v' h' := by
  cases Ep
  cases Ev
  rfl

theorem nativeKellerMixedSignedPureBPair_rank_match21
    {a a₁ : S} {b b₃ : T} {m q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (x : nativeHochTuple31 L v) (z : (M.hom b₃ (F.obj a)).X m)
    (s : NativeHochShape31 T b b₃) (P : NativeKellerSidePairSite21 s) :
    ∀ y : nativeHochTuple31 M s,
    let I : NativeGraphKellerIndex21 b a₁ := ⟨a,b₃,v,m,s⟩
    let B := nativeKellerSidePairFace21 M P (nativeHochDeg31 v+m)
    let J := nativeKellerMixedInternalFaceFromB21 F I B
    let X := nativeHochPureTensor31 (L:=L) v x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) s y)
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let ww := (nativeHochFill31 M s y).map (right F)
    let pDone := literalMixedGraphWalk21 F (nativeHochFill31 L v x) z (.nil b₃)
    let h : pDone.deg+ww.deg+(q+1)+1=n := by
      dsimp only [ww,pDone,n,I,nativeGraphKellerCellOutDegree21]
      simp only [Walk.deg_nil,Walk.deg_map,literalMixedGraphWalk_degree21,nativeHochFill_deg31]
      omega
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    let raw : List ((M.hom b (F.obj a₁)).X n) :=
      rawKellerWalkPurePairRows21 (L:=glue F) (n:=n) g pDone ww h
    some (-twist q (nativeKellerInteriorFaceHom21 F q I J C X)) =
      ((raw.drop (nativeKellerSidePairRank21 P)).map (fun z => twist (nativeHochDeg31 v) (-z))).head? := by
  cases nativeKellerSidePairCut21 P with
  | @located b₀ b₁ b₂ _ w u p j =>
    intro y
    obtain ⟨yw,yu,hy⟩ := nativeKellerPairBTupleSplit21 w (.cons (z:=b₂) p (.cons (z:=b₁) j u)) y
    rcases yu with ⟨bL,bR,t⟩
    subst y
    intro I B J X n ww pDone h g C raw
    let vv := nativeHochFill31 L v x
    let ww' := nativeHochFill31 M w yw
    let uu := nativeHochFill31 M u t
    let vG := ww'.map (right F)
    let uG := uu.map (right F)
    let bG := (right F).push b₁ b₂ p bL
    let bG' := (right F).push b₀ b₁ j bR
    let Q := Walk.cons (L:=glue F) bG (Walk.cons (L:=glue F) bG' uG)
    let pAfter := literalMixedGraphWalk21 F vv z ww'
    have hWW : ww=vG.append Q := by
      have hh := nativeHochFillAppend31 (L:=M) w (.cons (z:=b₂) p (.cons (z:=b₁) j u)) yw (bL,(bR,t))
      calc
        _ = (ww'.append (Walk.cons bL (Walk.cons bR uu))).map (right F) :=
          congrArg (fun W => W.map (right F)) hh
        _ = _ := by
          simp only [Walk.map_append,Walk.map_cons]
          rfl
    let i := nativeKellerSidePairRank21 (nativeKellerSidePairAfter21 (a₁:=b₁) w u p j)
    have hRank : nativeHochLength31 (nativeHochShapeOf31 vG) = i :=
      (nativeKellerPairRightFill_length21 F w yw).trans (nativeKellerSidePairAfter_rank21 (a₁:=b₁) w u p j).symm
    have hP : pDone.append vG=pAfter :=
      (literalMixedGraphWalk_appendRight21 F vv z (.nil b₃) ww').symm
    have h₀ : pDone.deg+(vG.append Q).deg+(q+1)+1=n := by rw [←hWW]; exact h
    have h₁ : (pDone.append vG).deg+Q.deg+(q+1)+1=n := by
      rw [Walk.deg_append]
      rw [Walk.deg_append] at h₀
      omega
    have h₂ : pAfter.deg+Q.deg+(q+1)+1=n := by rw [←hP]; exact h₁
    let V := (M.hom b (F.obj a₁)).X n
    have hBase : raw=(show List V from rawKellerWalkPurePairRows21 (L:=glue F) (n:=n) g pDone (vG.append Q) h₀) :=
      nativeKellerRawBPairRows_congr21 F g pDone pDone ww (vG.append Q) h h₀ rfl hWW
    have hDrop : raw.drop i=(show List V from rawKellerWalkPurePairRows21 (L:=glue F) (n:=n) g pAfter Q h₂) := by
      calc
        _ = (show List V from rawKellerWalkPurePairRows21 (L:=glue F) (n:=n) g pDone (vG.append Q) h₀).drop i :=
          congrArg (List.drop i) hBase
        _ = (show List V from rawKellerWalkPurePairRows21 (L:=glue F) (n:=n) g (pDone.append vG) Q h₁) := by
          rw [←hRank]
          exact rawKellerWalkPurePairRows_drop_append21 g pDone vG Q h₀
        _ = _ := nativeKellerRawBPairRows_congr21 F g (pDone.append vG) pAfter Q Q h₁ h₂ hP rfl
    let Z : V := collapse (L:=glue F) g pAfter bG bG' uG h₂
    let zz : List V := rawKellerWalkPurePairRows21 (L:=glue F) g
      (pAfter.append (Walk.cons bG (.nil _))) (Walk.cons bG' uG)
      (by simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil]
          dsimp only [Q] at h₂
          rw [Walk.deg_cons,Walk.deg_cons] at h₂
          omega)
    have hRow : (show List V from rawKellerWalkPurePairRows21 (L:=glue F) (n:=n) g pAfter Q h₂) = Z::zz :=
      rawKellerWalkPurePairRows_cons_cons21 g pAfter bG bG' uG h₂
    have hAt : (raw.drop i).head?=some Z := congrArg List.head? (hDrop.trans hRow)
    have hHead (u : List V) :
        (u.map (fun s => twist (nativeHochDeg31 v) (-s))).head? =
          u.head?.map (fun s => twist (nativeHochDeg31 v) (-s)) := by cases u <;> rfl
    change some (-twist q (nativeKellerInteriorFaceHom21 F q I J C X)) =
      ((raw.drop i).map (fun s => twist (nativeHochDeg31 v) (-s))).head?
    rw [hHead,hAt]
    exact congrArg some (nativeKellerMixedSignedPureBMerge_match21 F R v w u x z yw bL bR t)

theorem nativeKellerMixedSignedPureBRoster_match21
    {a a₁ : S} {b b₃ : T} {m q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (s : NativeHochShape31 T b b₃)
    (x : nativeHochTuple31 L v) (z : (M.hom b₃ (F.obj a)).X m) (y : nativeHochTuple31 M s) :
    let I : NativeGraphKellerIndex21 b a₁ := ⟨a,b₃,v,m,s⟩
    let X := nativeHochPureTensor31 (L:=L) v x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) s y)
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let ww := (nativeHochFill31 M s y).map (right F)
    let pDone := literalMixedGraphWalk21 F (nativeHochFill31 L v x) z (.nil b₃)
    let h : pDone.deg+ww.deg+(q+1)+1=n := by
      dsimp only [ww,pDone,n,I,nativeGraphKellerCellOutDegree21]
      simp only [Walk.deg_nil,Walk.deg_map,literalMixedGraphWalk_degree21,nativeHochFill_deg31]
      omega
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    let raw : List ((M.hom b (F.obj a₁)).X n) :=
      rawKellerWalkPurePairRows21 (L:=glue F) (n:=n) g pDone ww h
    (nativeKellerBarSideMergeFaces21 M s (nativeHochDeg31 v+m)).map
      (fun J => -twist q (nativeKellerInteriorFaceHom21 F q I (nativeKellerMixedInternalFaceFromB21 F I J) C X)) =
      raw.map (fun w => twist (nativeHochDeg31 v) (-w)) := by
  intro I X n ww pDone h g C raw
  let V := (M.hom b (F.obj a₁)).X n
  let R₀ : List (NativeKellerSidePairSite21 s) := nativeKellerSidePairSites21 s
  let eval (J : NativeKellerBarSideFace21 M s) : V :=
    -twist q (nativeKellerInteriorFaceHom21 F q I (nativeKellerMixedInternalFaceFromB21 F I J) C X)
  let val (P : NativeKellerSidePairSite21 s) : V := eval (nativeKellerSidePairFace21 M P (nativeHochDeg31 v+m))
  let phase (a : V) := twist (nativeHochDeg31 v) (-a)
  change (nativeKellerBarSideMergeFaces21 M s (nativeHochDeg31 v+m)).map eval=raw.map phase
  rw [← nativeKellerSidePairSites_faces21 M s (nativeHochDeg31 v+m),List.map_map]
  change R₀.map val=raw.map phase
  have hRankList : R₀.map nativeKellerSidePairRank21 = List.range (nativeHochLength31 s-1) :=
    nativeKellerSidePairSites_rank21 s
  have hLen : R₀.length=nativeHochLength31 s-1 := by
    have hN := congrArg List.length hRankList
    simpa only [List.length_map,List.length_range] using hN
  have hRaw : raw.length=nativeHochLength31 s-1 :=
    (rawKellerWalkPurePairRows_length21 g ww pDone h).trans (congrArg (·-1) (nativeKellerPairRightFill_length21 F s y))
  apply List.ext_getElem
  · simpa only [List.length_map] using hLen.trans hRaw.symm
  · intro i hi hj
    have hSite : i<R₀.length := by simpa only [List.length_map] using hi
    let P := R₀[i]'hSite
    have hP : R₀[i]? = some P := List.getElem?_eq_some_iff.mpr ⟨hSite,rfl⟩
    have hiN : i<nativeHochLength31 s-1 := by simpa only [hLen] using hSite
    have hiRank : nativeKellerSidePairRank21 P=i := by
      have er := congrArg (fun l : List ℕ => l[i]?) hRankList
      change (R₀.map nativeKellerSidePairRank21)[i]? =
        (List.range (nativeHochLength31 s-1))[i]? at er
      rw [List.getElem?_map,hP,List.getElem?_range hiN] at er
      exact Option.some.inj er
    have hFace : some (val P) = ((raw.drop i).map phase).head? := by
      have er : some (val P)=((raw.drop (nativeKellerSidePairRank21 P)).map phase).head? :=
        nativeKellerMixedSignedPureBPair_rank_match21 F R v x z s P y
      rw [hiRank] at er
      exact er
    have hHead (l : List V) : (l.map phase).head? = l.head?.map phase := by
      cases l <;> rfl
    apply Option.some.inj
    calc
      _ = (R₀.map val)[i]? := (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩).symm
      _ = some (val P) := by
        rw [List.getElem?_map,hP]
        rfl
      _ = ((raw.drop i).map phase).head? := hFace
      _ = (raw.map phase)[i]? := by rw [hHead,List.head?_drop,List.getElem?_map]
      _ = _ := List.getElem?_eq_some_iff.mpr ⟨hj,rfl⟩

#print axioms nativeKellerMixedSignedPureBPair_rank_match21
#print axioms nativeKellerMixedSignedPureBRoster_match21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
