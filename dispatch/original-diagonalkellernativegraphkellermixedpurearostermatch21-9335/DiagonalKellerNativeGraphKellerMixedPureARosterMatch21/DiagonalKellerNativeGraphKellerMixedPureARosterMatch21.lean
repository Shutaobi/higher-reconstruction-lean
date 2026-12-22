import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedPureAPairRankMatch21
import HigherReconstruction.DiagonalKellerLiteralWalkPurePairOrdinal21

/-! Equality of the complete, ordered pure-A merge list on the
original mixed Hom coefficient row. Each position is compared
with the old scan at the same ordinal, including zero values
and repeated values. This is not an equality of sets or just sums. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedSignedPureARoster_match21
    {c a₃ : S} {b₀ b : T} {m q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (s : NativeHochShape31 S c a₃) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L s) (z : (M.hom b (F.obj c)).X m) (t : nativeHochTuple31 M u) :
    let I : NativeGraphKellerIndex21 b₀ a₃ := ⟨c,b,s,m,u⟩
    let X := nativeHochPureTensor31 (L:=L) s x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u t)
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let ww := (nativeHochFill31 L s x).map (left F)
    let bRest := Walk.cons (L:=glue F) z ((nativeHochFill31 M u t).map (right F))
    let h : (Walk.nil (L:=glue F) (Sum.inl a₃)).deg+ww.deg+bRest.deg+(q+1)+1=n := by
      dsimp only [ww,bRest,n,I,nativeGraphKellerCellOutDegree21]
      simp only [deg_nil,deg_map,deg_cons,nativeHochFill_deg31]
      omega
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    let raw : List ((M.hom b₀ (F.obj a₃)).X n) :=
      rawKellerWalkPrefixPurePairRows21 (L:=glue F) (n:=n) g (.nil (Sum.inl a₃)) ww bRest h
    (nativeKellerBarSideMergeFaces21 L s 0).map
      (fun J => -twist q (nativeKellerInteriorFaceHom21 F q I (nativeKellerMixedInternalFaceFromA21 F I J) C X)) =
      raw.map (fun a => twist (nativeHochDeg31 s) (-a)) := by
  intro I X n ww bRest h g C raw
  let V := (M.hom b₀ (F.obj a₃)).X n
  let R₀ : List (NativeKellerSidePairSite21 s) := nativeKellerSidePairSites21 s
  let eval (J : NativeKellerBarSideFace21 L s) : V :=
    -twist q (nativeKellerInteriorFaceHom21 F q I (nativeKellerMixedInternalFaceFromA21 F I J) C X)
  let val (P : NativeKellerSidePairSite21 s) : V := eval (nativeKellerSidePairFace21 L P 0)
  let phase (a : V) := twist (nativeHochDeg31 s) (-a)
  change (nativeKellerBarSideMergeFaces21 L s 0).map eval = raw.map phase
  rw [← nativeKellerSidePairSites_faces21 L s 0,List.map_map]
  change R₀.map val=raw.map phase
  have hRankList : R₀.map nativeKellerSidePairRank21 = List.range (nativeHochLength31 s-1) :=
    nativeKellerSidePairSites_rank21 s
  have hLen : R₀.length=nativeHochLength31 s-1 := by
    have hN := congrArg List.length hRankList
    simpa only [List.length_map,List.length_range] using hN
  have hShape : ∀ {c' a₃' : S} (s' : NativeHochShape31 S c' a₃') (x' : nativeHochTuple31 L s'),
      nativeHochLength31 (nativeHochShapeOf31 ((nativeHochFill31 L s' x').map (left F))) =
        nativeHochLength31 s' := by
    intro c' a₃' s'
    induction s' with
    | nil =>
      intro x'
      rfl
    | cons p v ih =>
      intro x'
      exact congrArg (·+1) (ih x'.2)
  have hRaw : raw.length=nativeHochLength31 s-1 :=
    (rawKellerWalkPrefixPurePairRows_length21 g ww bRest (.nil (Sum.inl a₃)) h).trans
      (congrArg (·-1) (hShape s x))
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
      have er : some (val P) = ((raw.drop (nativeKellerSidePairRank21 P)).map phase).head? :=
        nativeKellerMixedSignedPureAPair_rank_match21 F R s P u z t x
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

#print axioms nativeKellerMixedSignedPureARoster_match21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
