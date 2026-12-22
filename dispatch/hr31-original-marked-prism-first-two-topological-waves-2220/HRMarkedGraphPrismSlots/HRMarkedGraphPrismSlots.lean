import HigherReconstruction.HRMarkedGraphSeamPrism
import HigherReconstruction.HRMarkedGeneralCupScanPrefix

/-!
# Linearity of each actual prism value in a literal marked arrow

The left/right subword containing the slot is mapped by precisely
its actual graph inclusion. The very same seamed word then reads
the linear slot of the original graph cochain. This proof covers
both locations of the cut and all surrounding words.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z c d : S} {p r n : ℤ}
set_option maxHeartbeats 3800000
set_option maxRecDepth 7700

def auditPrismSignMap (k : Type u) [Field k] (V : Type*) [AddCommGroup V] [Module k V]
    (s : ℤ) : V →ₗ[k] V :=
  if s%2=0 then -LinearMap.id else LinearMap.id

theorem audit_prism_sign_map_apply {V : Type*} [AddCommGroup V] [Module k V]
    (s : ℤ) (z : V) : auditPrismSignMap k V s z = -twist s z := by
  by_cases h : s%2=0 <;> simp [auditPrismSignMap,twist,h]

theorem audit_prism_piece_left_slot (f : TermsAt (glue F) r) (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L c d) (w : Walk L x c)
    (h : v.deg+(p-1+u.deg)+w.deg+(r-1)=n) :
    ∃ e : (L.hom d y).X p →ₗ[k] (M.hom (F.obj x) (F.obj z)).X n,
      ∀ a, auditSeamPrismPiece F f n
        (⟨c,v.append (.cons a u),w⟩ : AuditLiteralCut L x z) = e a := by
  let V := v.map (left F)
  let W := auditSeamAtCut F (⟨c,u,w⟩ : AuditLiteralCut L x d)
  let b := v.deg+(p-1+u.deg)
  have Hb : V.deg+(p-1+W.deg)+r=n := by
    dsimp only [V,W]
    rw [deg_map,audit_seam_at_cut_weight]
    change v.deg+(p-1+(u.deg+w.deg-1))+r=n
    omega
  obtain ⟨e,he⟩ := hf (p:=p) (n:=n) V W Hb
  refine ⟨(auditPrismSignMap k _ b).comp (e.comp ((left F).push d y p)),fun a => ?_⟩
  let U : AuditLiteralCut L x z := ⟨c,v.append (.cons a u),w⟩
  have hu : U.pre.deg=b := by change (v.append (.cons a u)).deg=b; rw [deg_append,deg_cons]
  have hG : U.pre.deg+U.tail.deg-1+r=n := by
    rw [hu]
    change b+w.deg-1+r=n
    dsimp only [b]
    omega
  have hword : auditSeamAtCut F U = V.append (.cons ((left F).push d y p a) W) := by
    unfold auditSeamAtCut
    change ((v.append (.cons a u)).map (left F)).append _ = _
    rw [map_append,map_cons,audit_cup_slot_append_assoc,append_cons]
    rfl
  have H : f (auditSeamAtCut F U) (n:=n)
      (by rw [audit_seam_at_cut_weight]; omega) = e ((left F).push d y p a) :=
    (term_congr f hword).trans (he ((left F).push d y p a))
  change auditSeamPrismPiece F f n U = auditPrismSignMap k _ b (e ((left F).push d y p a))
  unfold auditSeamPrismPiece
  rw [dif_pos hG,hu]
  exact (congrArg (fun x : (M.hom (F.obj x) (F.obj z)).X n => -twist b x) H).trans
    (audit_prism_sign_map_apply (k:=k) b _).symm

theorem audit_prism_piece_right_slot (f : TermsAt (glue F) r) (hf : Multilinear f)
    (v : Walk L c z) (u : Walk L y c) (w : Walk L x d)
    (h : v.deg+u.deg+(p-1+w.deg)+(r-1)=n) :
    ∃ e : (L.hom d y).X p →ₗ[k] (M.hom (F.obj x) (F.obj z)).X n,
      ∀ a, auditSeamPrismPiece F f n
        (⟨c,v,u.append (.cons a w)⟩ : AuditLiteralCut L x z) = e a := by
  let V := auditSeamAtCut F (⟨c,v,u⟩ : AuditLiteralCut L y z)
  let W := (w.map F).map (right F)
  have Hv : V.deg+(p-1+W.deg)+r=n := by
    dsimp only [V,W]
    rw [audit_seam_at_cut_weight,deg_map,deg_map]
    change (v.deg+u.deg-1)+(p-1+w.deg)+r=n
    omega
  obtain ⟨e,he⟩ := hf (p:=p) (n:=n) V W Hv
  let g := ((right F).push (F.obj d) (F.obj y) p).comp (F.push d y p)
  refine ⟨(auditPrismSignMap k _ v.deg).comp (e.comp g),fun a => ?_⟩
  let U : AuditLiteralCut L x z := ⟨c,v,u.append (.cons a w)⟩
  have hG : U.pre.deg+U.tail.deg-1+r=n := by
    change v.deg+(u.append (.cons a w)).deg-1+r=n
    rw [deg_append,deg_cons]
    omega
  have hword : auditSeamAtCut F U = V.append (.cons (g a) W) := by
    unfold auditSeamAtCut
    change (v.map (left F)).append
        (.cons (seam F c).val (((u.append (.cons a w)).map F).map (right F))) =
      ((v.map (left F)).append (.cons (seam F c).val ((u.map F).map (right F)))).append
        (.cons (g a) W)
    rw [map_append,map_cons,map_append,map_cons,audit_cup_slot_append_assoc,append_cons]
    rfl
  have H : f (auditSeamAtCut F U) (n:=n)
      (by rw [audit_seam_at_cut_weight]; omega) = e (g a) :=
    (term_congr f hword).trans (he (g a))
  change auditSeamPrismPiece F f n U = auditPrismSignMap k _ v.deg (e (g a))
  unfold auditSeamPrismPiece
  rw [dif_pos hG]
  exact (congrArg (fun x : (M.hom (F.obj x) (F.obj z)).X n => -twist v.deg x) H).trans
    (audit_prism_sign_map_apply (k:=k) v.deg _).symm

#print axioms audit_prism_sign_map_apply
#print axioms audit_prism_piece_left_slot
#print axioms audit_prism_piece_right_slot
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
