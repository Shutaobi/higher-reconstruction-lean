import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedPureAMergeCompare21
import HigherReconstruction.DiagonalKellerLiteralWalkRawPurePairDrop21
import HigherReconstruction.DiagonalKellerNativeHochBarSidePairCut21

/-! At an arbitrary actual A merge occurrence, the old finite
prefix scan at that same ordinal reads the signed typed Hom face.
The carrier is the original ordered mixed Hom fiber; both views
evaluate the same R on the same one-P_F word. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

private theorem nativeKellerPairTupleAppend_onto21 {a b c : S}
    (v : NativeHochShape31 S b c) (w : NativeHochShape31 S a b) :
    ∀ x : nativeHochTuple31 L (nativeHochShapeAppend31 v w),
      ∃ (y : nativeHochTuple31 L v) (z : nativeHochTuple31 L w),
        nativeHochTupleAppend31 (L:=L) v w y z=x := by
  induction v with
  | nil =>
    intro x
    exact ⟨PUnit.unit,x,rfl⟩
  | @cons b c p v ih =>
    intro x
    change (L.hom b c).X p × nativeHochTuple31 L (nativeHochShapeAppend31 v w) at x
    rcases x with ⟨a,x⟩
    obtain ⟨y,z,e⟩ := ih x
    exact ⟨(a,y),z,congrArg (fun x' => (a,x')) e⟩

private theorem nativeKellerPairLeftFill_length21 {a b : S}
    (v : NativeHochShape31 S a b) : ∀ x : nativeHochTuple31 L v,
      nativeHochLength31 (nativeHochShapeOf31 ((nativeHochFill31 L v x).map (left F))) =
        nativeHochLength31 v := by
  induction v with
  | nil =>
    intro x
    rfl
  | cons p v ih =>
    intro x
    exact congrArg (·+1) (ih x.2)

private theorem nativeKellerPairRawRemaining_congr21 {a b c e : S ⊕ T} {r n : ℤ}
    (f : TermsAt (glue F) r) (p : Walk (glue F) c e)
    (v v' : Walk (glue F) b c) (u : Walk (glue F) a b)
    (h : p.deg+v.deg+u.deg+r+1=n) (h' : p.deg+v'.deg+u.deg+r+1=n) (E : v=v') :
    rawKellerWalkPrefixPurePairRows21 f p v u h = rawKellerWalkPrefixPurePairRows21 f p v' u h' := by
  cases E
  rfl

theorem nativeKellerMixedSignedPureAPair_rank_match21
    {c a₃ : S} {b₀ b : T} {m q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (s : NativeHochShape31 S c a₃) (P : NativeKellerSidePairSite21 s)
    (u : NativeHochShape31 T b₀ b) (z : (M.hom b (F.obj c)).X m) (t : nativeHochTuple31 M u) :
    ∀ x : nativeHochTuple31 L s,
    let I : NativeGraphKellerIndex21 b₀ a₃ := ⟨c,b,s,m,u⟩
    let A := nativeKellerSidePairFace21 L P 0
    let J := nativeKellerMixedInternalFaceFromA21 F I A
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
    some (-twist q (nativeKellerInteriorFaceHom21 F q I J C X)) =
      ((raw.drop (nativeKellerSidePairRank21 P)).map (fun a => twist (nativeHochDeg31 s) (-a))).head? := by
  cases nativeKellerSidePairCut21 P with
  | @located a₀ a₁ a₂ _ v w p j =>
    intro x
    obtain ⟨xv,xw,hx⟩ := nativeKellerPairTupleAppend_onto21 v (.cons (z:=a₂) p (.cons (z:=a₁) j w)) x
    rcases xw with ⟨a,a',y⟩
    subst x
    intro I A J X n ww bRest h g C raw
    let vv := nativeHochFill31 L v xv
    let ww' := nativeHochFill31 L w y
    let uu := nativeHochFill31 M u t
    let vG := vv.map (left F)
    let wG := ww'.map (left F)
    let aG := (left F).push a₁ a₂ p a
    let aG' := (left F).push a₀ a₁ j a'
    let Q := Walk.cons (L:=glue F) aG (Walk.cons (L:=glue F) aG' wG)
    let N₀ := Walk.nil (L:=glue F) (Sum.inl a₃)
    have hWW : ww=vG.append Q := by
      have hh := nativeHochFillAppend31 (L:=L) v (.cons (z:=a₂) p (.cons (z:=a₁) j w)) xv (a,(a',y))
      calc
        _ = (vv.append (Walk.cons a (Walk.cons a' ww'))).map (left F) :=
          congrArg (fun W => W.map (left F)) hh
        _ = _ := by
          simp only [Walk.map_append,Walk.map_cons]
          rfl
    have hRank : nativeHochLength31 (nativeHochShapeOf31 vG) =
        nativeKellerSidePairRank21 (nativeKellerSidePairAfter21 (a₁:=a₁) v w p j) :=
      (nativeKellerPairLeftFill_length21 F v xv).trans (nativeKellerSidePairAfter_rank21 (a₁:=a₁) v w p j).symm
    have h₀ : N₀.deg+(vG.append Q).deg+bRest.deg+(q+1)+1=n := by rw [←hWW]; exact h
    have h₁ : vG.deg+Q.deg+bRest.deg+(q+1)+1=n := by
      rw [Walk.deg_nil,zero_add,Walk.deg_append] at h₀
      exact h₀
    have hCollapse : vG.deg+(p-1+(j-1+(wG.append bRest).deg))+(q+1)+1=n := by
      rw [Walk.deg_append]
      have h' := h₁
      dsimp only [Q] at h'
      rw [Walk.deg_cons,Walk.deg_cons] at h'
      omega
    have hScan : (raw.drop (nativeKellerSidePairRank21 (nativeKellerSidePairAfter21 (a₁:=a₁) v w p j))).head? =
        some (show (M.hom b₀ (F.obj a₃)).X n from collapse (L:=glue F) g vG aG aG' (wG.append bRest) hCollapse) := by
      let V := (M.hom b₀ (F.obj a₃)).X n
      let i := nativeKellerSidePairRank21 (nativeKellerSidePairAfter21 (a₁:=a₁) v w p j)
      have hBase : raw = (show List V from rawKellerWalkPrefixPurePairRows21 (L:=glue F) (n:=n) g N₀ (vG.append Q) bRest h₀) :=
        nativeKellerPairRawRemaining_congr21 F g N₀ ww (vG.append Q) bRest h h₀ hWW
      have hDrop : (raw.drop i) =
          (show List V from rawKellerWalkPrefixPurePairRows21 (L:=glue F) (n:=n) g vG Q bRest h₁) := by
        calc
          _ = (show List V from rawKellerWalkPrefixPurePairRows21 (L:=glue F) (n:=n) g N₀ (vG.append Q) bRest h₀).drop i :=
            congrArg (List.drop i) hBase
          _ = _ := by
            change (show List V from rawKellerWalkPrefixPurePairRows21 (L:=glue F) (n:=n) g N₀ (vG.append Q) bRest h₀).drop
              (nativeKellerSidePairRank21 (nativeKellerSidePairAfter21 (a₁:=a₁) v w p j)) = _
            rw [← hRank]
            exact rawKellerWalkPrefixPurePairRows_drop_append21 g vG Q bRest N₀ h₀
      let zs : List V := rawKellerWalkPrefixPurePairRows21 (L:=glue F) (n:=n) g
        (vG.append (Walk.cons aG (.nil _))) (Walk.cons aG' wG) bRest
        (by simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil]
            rw [Walk.deg_append] at hCollapse
            omega)
      have hh : (show List V from rawKellerWalkPrefixPurePairRows21 (L:=glue F) (n:=n) g vG Q bRest h₁) =
          (show V from collapse (L:=glue F) g vG aG aG' (wG.append bRest) hCollapse) :: zs :=
        rawKellerWalkPrefixPurePairRows_cons_cons21 g vG aG aG' wG bRest h₁
      exact congrArg List.head? (hDrop.trans hh)
    have hFace := nativeKellerMixedSignedPureAMerge_match21 F R v w u xv a a' y z t
    have hTail (Y : List ((M.hom b₀ (F.obj a₃)).X n)) :
        (Y.map (fun a => twist (nativeHochDeg31 (nativeHochShapeAppend31 v (.cons (z:=a₂) p (.cons (z:=a₁) j w)))) (-a))).head? =
          Y.head?.map (fun a => twist (nativeHochDeg31 (nativeHochShapeAppend31 v (.cons (z:=a₂) p (.cons (z:=a₁) j w)))) (-a)) := by
      cases Y <;> rfl
    rw [hTail,hScan]
    exact congrArg some hFace

#print axioms nativeKellerMixedSignedPureAPair_rank_match21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
