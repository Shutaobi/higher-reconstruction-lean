import HigherReconstruction.HRMarkedGraphPrismSlots
import HigherReconstruction.HRMarkedGraphPrismOutput

/-!
# Linearity of the complete original seam-prism cochain

The first cut and the remaining scan have the same marked slot.
Induction first keeps that slot in a fixed prefix, and then moves
through the word up to the slot. The result covers every actual cut
of every original word, not only single-letter or closed inputs.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z c d : S} {p r n : ℤ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 7800

theorem audit_prism_scan_prefix_slot (f : TermsAt (glue F) r) (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L c d) (w : Walk L x c)
    (h : v.deg+(p-1+u.deg)+w.deg+(r-1)=n) :
    ∃ e : (L.hom d y).X p →ₗ[k] (M.hom (F.obj x) (F.obj z)).X n,
      ∀ a, auditSeamPrismScan F f (v.append (.cons a u)) w n = e a := by
  induction w with
  | nil =>
    obtain ⟨e,he⟩ := audit_prism_piece_left_slot F f hf (p:=p) v u (.nil x) h
    refine ⟨e,fun a => ?_⟩
    change auditSeamPrismPiece F f n (⟨x,v.append (.cons a u),.nil x⟩ : AuditLiteralCut L x z)+0=e a
    rw [add_zero,he]
  | @cons i j q b w ih =>
    let U := Walk.cons (y:=i) (z:=j) b (.nil i)
    have ht : v.deg+(p-1+(u.append U).deg)+w.deg+(r-1)=n := by
      dsimp only [U]
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    obtain ⟨e,he⟩ := audit_prism_piece_left_slot F f hf (p:=p) v u (.cons b w) h
    obtain ⟨E,hE⟩ := ih (u.append U) ht
    refine ⟨e+E,fun a => ?_⟩
    have A : (v.append (.cons a u)).append U = v.append (.cons a (u.append U)) :=
      (audit_cup_slot_append_assoc v (.cons a u) U).trans
        (congrArg (v.append) (append_cons a u U))
    rw [audit_seam_prism_scan_cons,he]
    change e a+auditSeamPrismScan F f ((v.append (.cons a u)).append U) w n=(e+E) a
    rw [A,hE,LinearMap.add_apply]

theorem audit_prism_scan_suffix_slot (f : TermsAt (glue F) r) (hf : Multilinear f)
    (v : Walk L c z) (u : Walk L y c) (w : Walk L x d)
    (h : v.deg+u.deg+(p-1+w.deg)+(r-1)=n) :
    ∃ e : (L.hom d y).X p →ₗ[k] (M.hom (F.obj x) (F.obj z)).X n,
      ∀ a, auditSeamPrismScan F f v (u.append (.cons a w)) n = e a := by
  induction u with
  | nil =>
    obtain ⟨e,he⟩ := audit_prism_piece_right_slot F f hf (p:=p) v (.nil y) w h
    have ht : v.deg+(p-1+(Walk.nil (L:=L) d).deg)+w.deg+(r-1)=n := by
      rw [deg_nil]
      rw [deg_nil] at h
      omega
    obtain ⟨E,hE⟩ := audit_prism_scan_prefix_slot F f hf (p:=p) v (.nil d) w ht
    refine ⟨e+E,fun a => ?_⟩
    change auditSeamPrismScan F f v (.cons a w) n=(e+E) a
    rw [audit_seam_prism_scan_cons]
    exact congrArg₂ (·+·) (he a) (hE a)
  | @cons i j q b u ih =>
    let U := Walk.cons (y:=i) (z:=j) b (.nil i)
    have ht : (v.append U).deg+u.deg+(p-1+w.deg)+(r-1)=n := by
      dsimp only [U]
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    obtain ⟨e,he⟩ := audit_prism_piece_right_slot F f hf (p:=p) v (.cons b u) w h
    obtain ⟨E,hE⟩ := ih (v.append U) ht
    refine ⟨e+E,fun a => ?_⟩
    rw [append_cons,audit_seam_prism_scan_cons]
    exact congrArg₂ (·+·) (he a) (hE a)

theorem audit_original_graph_prism_multilinear (f : TermsAt (glue F) r) (hf : Multilinear f)
    (v : Walk L y z) (w : Walk L x d) (h : v.deg+(p-1+w.deg)+(r-1)=n) :
    ∃ e : (L.hom d y).X p →ₗ[k] (M.hom (F.obj x) (F.obj z)).X n,
      ∀ a, auditSeamPrism F f (v.append (.cons a w)) n = e a := by
  have h' : (Walk.nil (L:=L) z).deg+v.deg+(p-1+w.deg)+(r-1)=n := by rw [deg_nil,zero_add,h]
  exact audit_prism_scan_suffix_slot F f hf (.nil z) v w h'

#print axioms audit_prism_scan_prefix_slot
#print axioms audit_prism_scan_suffix_slot
#print axioms audit_original_graph_prism_multilinear
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
