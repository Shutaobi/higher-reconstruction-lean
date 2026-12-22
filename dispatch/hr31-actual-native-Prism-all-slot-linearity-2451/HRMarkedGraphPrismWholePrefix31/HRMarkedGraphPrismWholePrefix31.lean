import HigherReconstruction.HRMarkedGraphPrismOutput
import HigherReconstruction.HRMarkedGraphPrismSlots

/-! The whole actual seam prism is linear in a slot lying in the
already-scanned prefix. Both terms in each recursion use the original
same seam, and the added arrow stays in the unvaried suffix. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z c d : S} {p r n : ℤ}

theorem audit_seam_prism_scan_prefix_linear31 (f : TermsAt (glue F) r) (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L c d) (w : Walk L x c)
    (h : v.deg+(p-1+u.deg)+w.deg+(r-1)=n) :
    ∃ e : (L.hom d y).X p →ₗ[k] (M.hom (F.obj x) (F.obj z)).X n,
      ∀ a, auditSeamPrismScan F f (v.append (.cons a u)) w n = e a := by
  induction w with
  | nil x =>
    obtain ⟨e,he⟩ := audit_prism_piece_left_slot F f hf v u (.nil x) h
    refine ⟨e,fun a => ?_⟩
    change auditSeamPrismPiece F f n ⟨x,v.append (.cons a u),.nil x⟩ + 0 = e a
    rw [add_zero]
    exact he a
  | @cons x j c q b w ih =>
    obtain ⟨e,he⟩ := audit_prism_piece_left_slot F f hf v u (.cons b w) h
    let u' := u.append (.cons b (.nil j))
    have h' : v.deg+(p-1+u'.deg)+w.deg+(r-1)=n := by
      rw [deg_cons] at h
      dsimp only [u']
      rw [deg_append,deg_cons,deg_nil]
      omega
    obtain ⟨g,hg⟩ := ih u' h'
    refine ⟨e+g,fun a => ?_⟩
    rw [audit_seam_prism_scan_cons,he]
    have heq : (v.append (.cons a u)).append (.cons b (.nil j)) =
        v.append (.cons a u') := by
      rw [audit_cup_slot_append_assoc,append_cons]
    rw [heq,hg,LinearMap.add_apply]

#print axioms audit_seam_prism_scan_prefix_linear31
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
