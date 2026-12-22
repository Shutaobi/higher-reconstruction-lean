import HigherReconstruction.DiagonalKellerLiteralWalkRawPrefixLastSum21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedLeftSeamCompare21

/-! In the original A scan, keep the existing unary and proper
merge sums; the remaining last following is exactly the typed
left seam. The split is at the actual final A letter of the
same pure tuple and does not require zero extension. -/
noncomputable section
universe u v w t
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

variable {k : Type u} [Field k] {S : Type w}

theorem nativeKellerOriginalTupleAppend_exists21 (N : Table.{u,max u v,w} k S)
    {a b c : S} (v : NativeHochShape31 S b c) (u : NativeHochShape31 S a b) :
    ∀ t : nativeHochTuple31 N (nativeHochShapeAppend31 v u),
      ∃ (x : nativeHochTuple31 N v) (y : nativeHochTuple31 N u),
        nativeHochTupleAppend31 (L:=N) v u x y=t := by
  induction v with
  | nil =>
    intro t
    exact ⟨PUnit.unit,t,rfl⟩
  | @cons a₀ b₀ p v ih =>
    intro t
    change (N.hom a₀ b₀).X p × nativeHochTuple31 N (nativeHochShapeAppend31 v u) at t
    rcases t with ⟨x,t⟩
    obtain ⟨v₀,u₀,h⟩ := ih t
    exact ⟨(x,v₀),u₀,congrArg (fun w => (x,w)) h⟩

#print axioms nativeKellerOriginalTupleAppend_exists21
end HigherReconstruction.PointRecovery.Morita.Table.Walk

namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

private theorem nativeKellerAOldPrefixLists_congr21 {a b c d : S ⊕ T} {r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk (glue F) c d) (w w' : Walk (glue F) b c)
    (u : Walk (glue F) a b) (h : v.deg+w.deg+u.deg+r+1=n)
    (h' : v.deg+w'.deg+u.deg+r+1=n) (e : w=w') :
    rawKellerWalkScanPrefixFaces21 f v w u h=rawKellerWalkScanPrefixFaces21 f v w' u h' ∧
    rawKellerWalkPrefixUnaryRows21 f v w u h=rawKellerWalkPrefixUnaryRows21 f v w' u h' ∧
    rawKellerWalkPrefixPurePairRows21 f v w u h=rawKellerWalkPrefixPurePairRows21 f v w' u h' := by
  cases e
  exact ⟨rfl,rfl,rfl⟩

theorem nativeKellerMixedOldA_prefixSum_matchLeftSeam21 {a a₁ : S} {b₀ b : T} {p q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u) :
    ∀ x : nativeHochTuple31 L v,
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨a,b,v,p,u⟩
    let A : NativeGraphKellerCellInput21 F I :=
      nativeHochPureTensor31 (L:=L) v x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u y)
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let ww := (nativeHochFill31 L v x).map (left F)
    let uu := nativeHochFill31 M u y
    let bRest := Walk.cons (L:=glue F) z (uu.map (right F))
    let aStart := Walk.nil (L:=glue F) (Sum.inl a₁)
    let h : aStart.deg+ww.deg+bRest.deg+(q+1)+1=n := by
      dsimp only [aStart,ww,bRest,uu,n,I,nativeGraphKellerCellOutDegree21]
      simp only [deg_nil,deg_map,deg_cons,nativeHochFill_deg31]
      omega
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    let φ (a : (M.hom b₀ (F.obj a₁)).X n) := twist (nativeHochDeg31 v) (-a)
    ((rawKellerWalkScanPrefixFaces21 (L:=glue F) g aStart ww bRest h).map φ).sum =
      ((rawKellerWalkPrefixUnaryRows21 (L:=glue F) g aStart ww bRest h).map φ).sum+
      ((rawKellerWalkPrefixPurePairRows21 (L:=glue F) g aStart ww bRest h).map φ).sum+
      ((nativeKellerMixedLeftSeamFaces21 F I).map (fun J =>
        -twist q (nativeKellerInteriorFaceHom21 F q I J C A))).sum := by
  cases nativeHochLastView21 v with
  | nil =>
    intro x I A n ww uu bRest aStart h g C φ
    change (0 : (M.hom b₀ (F.obj a)).X n)=0+0+0
    simp only [add_zero]
  | last v j =>
    intro x
    obtain ⟨x',t,hx⟩ := nativeKellerOriginalTupleAppend_exists21 L v (.cons j (.nil a)) x
    rcases t with ⟨a₀,e₀⟩
    cases e₀
    subst x
    intro I A n ww uu bRest aStart h g C φ
    let vv := nativeHochFill31 L v x'
    let wg := vv.map (left F)
    let ag := (left F).push _ _ j a₀
    let vSplit := wg.append (Walk.cons ag (.nil (Sum.inl a)))
    have hW : ww=vSplit := by
      calc
        _ = (vv.append (Walk.cons a₀ (.nil a))).map (left F) :=
          congrArg (fun w => w.map (left F)) (nativeHochFillAppend31 (L:=L) v (.cons j (.nil a)) x' (a₀,PUnit.unit))
        _ = _ := by
          simp only [Walk.map_append,Walk.map_cons,Walk.map_nil]
          rfl
    have h₀ : aStart.deg+vSplit.deg+bRest.deg+(q+1)+1=n := by rw [←hW]; exact h
    have h₁ : wg.deg+(j-1+bRest.deg)+(q+1)+1=n := by
      have hh := h₀
      dsimp only [aStart,vSplit] at hh
      simp only [Walk.deg_nil,Walk.deg_append,Walk.deg_cons] at hh
      omega
    let End : (M.hom b₀ (F.obj a₁)).X n := following (L:=glue F) g wg ag bRest h₁
    have hCollapse : wg.deg+(j-1+(p-1+(uu.map (right F)).deg))+(q+1)+1=n := h₁
    let J : NativeKellerMixedInternalFace21 F I := nativeKellerMixedLeftSeamFace21 F (a₀:=a) v u j p
    have hList : nativeKellerMixedLeftSeamFaces21 F I=[J] :=
      nativeKellerMixedLeftSeamFaces_append21 F (a₀:=a) v u j p
    have hPhi : nativeHochDeg31 (nativeHochShapeAppend31 v (.cons j (.nil a)))=nativeHochDeg31 v+(j-1) := by
      calc
        _ = nativeHochDeg31 v+(j-1+0) := nativeHochShapeAppend_deg31 v (.cons j (.nil a))
        _ = _ := by omega
    have hEnd : φ End=(-twist q (nativeKellerInteriorFaceHom21 F q I J C A)) := by
      change twist (nativeHochDeg31 (nativeHochShapeAppend31 v (.cons j (.nil a))))
        (-collapse (L:=glue F) g wg ag z (uu.map (right F)) hCollapse) = _
      rw [hPhi]
      exact (nativeKellerMixedSignedLeftSeam_match21 F R v u x' a₀ z y).symm
    have hEndSum : φ End=((nativeKellerMixedLeftSeamFaces21 F I).map (fun J =>
        -twist q (nativeKellerInteriorFaceHom21 F q I J C A))).sum := by
      rw [hList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      exact hEnd
    obtain ⟨hS,hU,hP⟩ := nativeKellerAOldPrefixLists_congr21 F g aStart ww vSplit bRest h h₀ hW
    rw [hS,hU,hP,←hEndSum]
    exact rawKellerWalkScanPrefixFaces_append_last_map_sum21 g φ wg ag bRest aStart h₀

#print axioms nativeKellerMixedOldA_prefixSum_matchLeftSeam21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
