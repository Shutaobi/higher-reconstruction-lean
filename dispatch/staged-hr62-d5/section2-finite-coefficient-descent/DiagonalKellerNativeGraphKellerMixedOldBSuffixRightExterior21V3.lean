import HigherReconstruction.DiagonalKellerLiteralWalkRawFullLastSum21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightExteriorCompare21V2
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphPureRightMerge21

/-! In the old B scan, keep the same unary and proper merge sums.
The final term of that very scan is the independent right
exterior, on the same last B letter. The processed prefix still
contains A and the single original P_F. No zero extension is
needed for this B-suffix statement. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

private theorem nativeKellerBOldSuffixLists_congr21 {a b c : S ⊕ T} {r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk (glue F) b c) (w w' : Walk (glue F) a b)
    (h : v.deg+w.deg+r+1=n) (h' : v.deg+w'.deg+r+1=n) (e : w=w') :
    rawKellerWalkScanFaces21 f v w h=rawKellerWalkScanFaces21 f v w' h' ∧
    rawKellerWalkUnaryRows21 f v w h=rawKellerWalkUnaryRows21 f v w' h' ∧
    rawKellerWalkPurePairRows21 f v w h=rawKellerWalkPurePairRows21 f v w' h' := by
  cases e
  exact ⟨rfl,rfl,rfl⟩

private theorem nativeKellerBOldFinal_congr21 {a b c : S ⊕ T} {d r n : ℤ}
    (f : TermsAt (glue F) r) (v v' : Walk (glue F) b c)
    (x : ((glue F).hom a b).X d) (h : v.deg+(d-1+0)+r+1=n)
    (h' : v'.deg+(d-1+0)+r+1=n) (e : v=v') :
    finalFace f v x h=finalFace f v' x h' := by
  cases e
  rfl

theorem nativeKellerMixedOldB_suffixSum_matchRightExterior21 {a a₁ : S} {b₀ b : T} {p q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) (z : (M.hom b (F.obj a)).X p) :
    ∀ y : nativeHochTuple31 M u,
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨a,b,v,p,u⟩
    let A : NativeGraphKellerCellInput21 F I :=
      nativeHochPureTensor31 (L:=L) v x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u y)
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let vv := nativeHochFill31 L v x
    let ww := (nativeHochFill31 M u y).map (right F)
    let bStart := literalMixedGraphWalk21 F vv z (.nil b)
    let h : bStart.deg+ww.deg+(q+1)+1=n := by
      dsimp only [bStart,vv,ww,n,I,nativeGraphKellerCellOutDegree21]
      simp only [literalMixedGraphWalk_degree21,deg_nil,deg_map,nativeHochFill_deg31]
      omega
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    let φ (a : (M.hom b₀ (F.obj a₁)).X n) := twist (nativeHochDeg31 v) (-a)
    ((rawKellerWalkScanFaces21 (L:=glue F) g bStart ww h).map φ).sum =
      ((rawKellerWalkUnaryRows21 (L:=glue F) g bStart ww h).map φ).sum+
      ((rawKellerWalkPurePairRows21 (L:=glue F) g bStart ww h).map φ).sum+
        nativeKellerMixedRightOuterD21 F q C b₀ a₁ I A := by
  cases nativeHochLastView21 u with
  | nil =>
    intro y I A n vv ww bStart h g C φ
    have he : nativeKellerMixedRightOuterD21 F q C b₀ a₁ I=0 :=
      nativeKellerMixedRightOuterD_nil21 F v p q C
    change (0 : (M.hom b₀ (F.obj a₁)).X n)=0+0+nativeKellerMixedRightOuterD21 F q C b₀ a₁ I A
    simp only [he,LinearMap.zero_apply,add_zero]
  | last u j =>
    intro y
    obtain ⟨y',t,hy⟩ := nativeKellerOriginalTupleAppend_exists21 M u (.cons j (.nil b₀)) y
    rcases t with ⟨bLast,e₀⟩
    cases e₀
    subst y
    intro I A n vv ww bStart h g C φ
    let uu := nativeHochFill31 M u y'
    let ug := uu.map (right F)
    let bg := (right F).push _ _ j bLast
    let bSplit := ug.append (Walk.cons bg (.nil (Sum.inr b₀)))
    have hW : ww=bSplit := by
      calc
        _ = (uu.append (Walk.cons bLast (.nil b₀))).map (right F) :=
          congrArg (fun w => w.map (right F)) (nativeHochFillAppend31 (L:=M) u (.cons j (.nil b₀)) y' (bLast,PUnit.unit))
        _ = _ := by
          simp only [Walk.map_append,Walk.map_cons,Walk.map_nil]
          rfl
    have h₀ : bStart.deg+bSplit.deg+(q+1)+1=n := by rw [←hW]; exact h
    have h₁ : (bStart.append ug).deg+(j-1+0)+(q+1)+1=n := by
      have hh := h₀
      dsimp only [bSplit] at hh
      simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil] at hh ⊢
      omega
    let W₀ := literalMixedGraphWalk21 F vv z uu
    have he : bStart.append ug=W₀ :=
      (literalMixedGraphWalk_appendRight21 F vv z (.nil _) uu).symm
    have h₂ : W₀.deg+(j-1+0)+(q+1)+1=n := by rw [←he]; exact h₁
    let End : (M.hom b₀ (F.obj a₁)).X n := finalFace (L:=glue F) g (bStart.append ug) bg h₁
    have hEnd : End=(show (M.hom b₀ (F.obj a₁)).X n from finalFace (L:=glue F) g W₀ bg h₂) :=
      nativeKellerBOldFinal_congr21 F g (bStart.append ug) W₀ bg h₁ h₂ he
    have hOut : nativeKellerMixedRightOuterD21 F q C b₀ a₁ I A = φ End := by
      have hStrict : nativeKellerMixedRightOuterD21 F q C b₀ a₁ I A =
          φ (finalFace (L:=glue F) g W₀ bg h₂) :=
        nativeKellerMixedSignedRightExterior_match21 F R v u x z y' bLast
      exact hStrict.trans (congrArg φ hEnd.symm)
    obtain ⟨hS,hU,hP⟩ := nativeKellerBOldSuffixLists_congr21 F g bStart ww bSplit h h₀ hW
    rw [hS,hU,hP,hOut]
    exact rawKellerWalkScanFaces_append_last_map_sum21 g φ bStart ug bg h₀

#print axioms nativeKellerMixedOldB_suffixSum_matchRightExterior21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
