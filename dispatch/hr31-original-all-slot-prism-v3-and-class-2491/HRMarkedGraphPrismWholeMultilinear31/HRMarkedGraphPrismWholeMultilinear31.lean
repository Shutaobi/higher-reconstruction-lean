import HigherReconstruction.HRMarkedGraphPrismWholePrefix31

/-! The variable slot may lie anywhere in the actual native word,
including to the right of the moving seam. This is the homogeneous
cochain multilinearity needed to use the raw prism as a coboundary. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z c d : S} {p r n : ℤ}

theorem audit_seam_prism_scan_tail_linear31 (f : TermsAt (glue F) r) (hf : Multilinear f)
    (v : Walk L c z) (u : Walk L y c) (w : Walk L x d)
    (h : v.deg+u.deg+(p-1+w.deg)+(r-1)=n) :
    ∃ e : (L.hom d y).X p →ₗ[k] (M.hom (F.obj x) (F.obj z)).X n,
      ∀ a, auditSeamPrismScan F f v (u.append (.cons a w)) n = e a := by
  induction u with
  | nil =>
    obtain ⟨e,he⟩ := audit_prism_piece_right_slot F f hf v (.nil y) w h
    have hp : v.deg+(p-1+(.nil d : Walk L d d).deg)+w.deg+(r-1)=n := by
      rw [deg_nil] at h ⊢
      omega
    obtain ⟨g,hg⟩ := audit_seam_prism_scan_prefix_linear31 F f hf v (.nil d) w hp
    refine ⟨e+g,fun a => ?_⟩
    have e' : auditSeamPrismPiece F f n ⟨y,v,.cons a w⟩ = e a := he a
    rw [append_nil,audit_seam_prism_scan_cons,e',hg,LinearMap.add_apply]
  | @cons j c q b u ih =>
    obtain ⟨e,he⟩ := audit_prism_piece_right_slot F f hf v (.cons b u) w h
    let v' := v.append (.cons b (.nil j))
    have hp : v'.deg+u.deg+(p-1+w.deg)+(r-1)=n := by
      rw [deg_cons] at h
      dsimp only [v']
      rw [deg_append,deg_cons,deg_nil]
      omega
    obtain ⟨g,hg⟩ := ih v' hp
    refine ⟨e+g,fun a => ?_⟩
    calc
      _ = auditSeamPrismPiece F f n ⟨c,v,(Walk.cons b u).append (.cons a w)⟩ +
          auditSeamPrismScan F f v' (u.append (.cons a w)) n :=
        audit_seam_prism_scan_cons F f v b (u.append (.cons a w)) n
      _ = _ := by rw [he,hg,LinearMap.add_apply]

theorem audit_seam_prism_all_slot_linear31 (f : TermsAt (glue F) r) (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L x d) (h : v.deg+(p-1+u.deg)+(r-1)=n) :
    ∃ e : (L.hom d y).X p →ₗ[k] (M.hom (F.obj x) (F.obj z)).X n,
      ∀ a, auditSeamPrism F f (v.append (.cons a u)) n = e a :=
  audit_seam_prism_scan_tail_linear31 F f hf (.nil z) v u
    (by rw [deg_nil,zero_add]; exact h)

#print axioms audit_seam_prism_scan_tail_linear31
#print axioms audit_seam_prism_all_slot_linear31
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
