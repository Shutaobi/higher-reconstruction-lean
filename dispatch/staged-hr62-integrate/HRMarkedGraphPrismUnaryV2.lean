import HigherReconstruction.HRMarkedGraphSeamPrism

/-!
# Original unary faces before and after the seam

The opposite sign conventions after differentiating a prefix slot
and after crossing the degree-zero seam give the same marked
coefficient. Both identities are for arbitrary surrounding words
and genuine dg structure maps, not closed slots only.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z c d : S} {p r n : ℤ}
set_option maxHeartbeats 3300000
set_option maxRecDepth 7600

theorem audit_original_prism_unary_left (f : TermsAt (glue F) r)
    (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L c d) (w : Walk L x c)
    (h : v.deg+(p-1+u.deg+w.deg)+r=n) :
    -twist (v.deg+(p-1+u.deg))
       (inside f (v.map (left F)) ((left F).push d y p a)
          (auditSeamAtCut F (⟨c,u,w⟩ : AuditLiteralCut L x d)) (n:=n)
          (by simp only [deg_map,audit_seam_at_cut_weight]; omega)) =
    -twist (v.deg+(r-1))
       (-twist (v.deg+(p+1-1+u.deg))
          (f ((v.map (left F)).append (.cons ((left F).push d y (p+1) ((L.hom d y).d p a))
            (auditSeamAtCut F (⟨c,u,w⟩ : AuditLiteralCut L x d)))) (n:=n)
            (by simp only [deg_append,deg_cons,deg_map,audit_seam_at_cut_weight]; omega))) := by
  unfold inside
  rw [← deriv_map (left F) a]
  unfold Walk.Slot
  simp only [deg_map]
  unfold twist
  split <;> split <;> split <;> split <;> first | omega | simp

theorem audit_original_prism_unary_right (f : TermsAt (glue F) r)
    (v : Walk L c z) (u : Walk L y c) (a : (L.hom d y).X p) (w : Walk L x d)
    (h : v.deg+u.deg+(p-1+w.deg)+r=n) :
    -twist v.deg
       (inside f (auditSeamAtCut F (⟨c,v,u⟩ : AuditLiteralCut L y z))
         ((right F).push (F.obj d) (F.obj y) p (F.push d y p a))
         ((w.map F).map (right F)) (n:=n)
         (by simp only [audit_seam_at_cut_weight,deg_map]; omega)) =
    -twist (v.deg+u.deg+(r-1))
       (-twist v.deg
         (f ((auditSeamAtCut F (⟨c,v,u⟩ : AuditLiteralCut L y z)).append
           (.cons ((right F).push (F.obj d) (F.obj y) (p+1) (F.push d y (p+1) ((L.hom d y).d p a)))
             ((w.map F).map (right F)))) (n:=n)
           (by simp only [audit_seam_at_cut_weight,deg_append,deg_cons,deg_map]; omega))) := by
  unfold inside
  have E : ((glue F).hom ((right F).obj (F.obj d)) (.inr (F.obj y))).d p
        ((right F).push (F.obj d) (F.obj y) p (F.push d y p a)) =
      (right F).push (F.obj d) (F.obj y) (p+1) (F.push d y (p+1) ((L.hom d y).d p a)) := by
    change (M.hom (F.obj d) (F.obj y)).d p (F.push d y p a) =
      F.push d y (p+1) ((L.hom d y).d p a)
    exact (deriv_map F a).symm
  rw [E]
  unfold Walk.Slot
  simp only [audit_seam_at_cut_weight]
  unfold twist
  split <;> split <;> split <;> split <;> first | omega | simp

#print axioms audit_original_prism_unary_left
#print axioms audit_original_prism_unary_right
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
