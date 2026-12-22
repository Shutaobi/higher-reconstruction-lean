import HigherReconstruction.HRMarkedGraphSeamPrism
import HigherReconstruction.DiagonalWalkLinear

/-!
# Original adjacent-merge faces on either side of the seam

No seam arrow participates in these two faces. The actual
composition is transported by the left/right graph inclusion and
the original functor. When a left pair merges its cut weight
changes by one, exactly offsetting the cochain-degree shift.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z c d e : S} {p q r n : ℤ}
set_option maxHeartbeats 3300000
set_option maxRecDepth 7600

theorem audit_original_prism_merge_left (f : TermsAt (glue F) r)
    (v : Walk L y z) (a : (L.hom d y).X p) (b : (L.hom e d).X q)
    (u : Walk L c e) (w : Walk L x c)
    (h : v.deg+(p-1+(q-1+u.deg))+w.deg+r=n) :
    -twist (v.deg+(p-1+(q-1+u.deg)))
       (collapse f (v.map (left F)) ((left F).push d y p a) ((left F).push e d q b)
          (auditSeamAtCut F (⟨c,u,w⟩ : AuditLiteralCut L x e)) (n:=n)
          (by simp only [deg_map,audit_seam_at_cut_weight]; omega)) =
    twist (v.deg+(r-1)+(p-1))
       (-twist (v.deg+(p+q-1+u.deg))
          (f ((v.map (left F)).append
            (.cons ((left F).push e y (p+q) (L.m rfl a b))
              (auditSeamAtCut F (⟨c,u,w⟩ : AuditLiteralCut L x e)))) (n:=n)
            (by simp only [deg_append,deg_cons,deg_map,audit_seam_at_cut_weight]; omega))) := by
  unfold collapse
  rw [← mul_map (left F) rfl a b]
  unfold Walk.Slot
  simp only [deg_map]
  unfold twist
  split <;> split <;> split <;> split <;> first | omega | simp

theorem audit_original_prism_merge_right (f : TermsAt (glue F) r)
    (v : Walk L c z) (u : Walk L y c) (a : (L.hom d y).X p) (b : (L.hom e d).X q)
    (w : Walk L x e) (h : v.deg+u.deg+(p-1+(q-1+w.deg))+r=n) :
    -twist v.deg
       (collapse f (auditSeamAtCut F (⟨c,v,u⟩ : AuditLiteralCut L y z))
         ((right F).push (F.obj d) (F.obj y) p (F.push d y p a))
         ((right F).push (F.obj e) (F.obj d) q (F.push e d q b))
         ((w.map F).map (right F)) (n:=n)
         (by simp only [audit_seam_at_cut_weight,deg_map]; omega)) =
    twist (v.deg+u.deg+(r-1)+(p-1))
       (-twist v.deg
         (f ((auditSeamAtCut F (⟨c,v,u⟩ : AuditLiteralCut L y z)).append
           (.cons ((right F).push (F.obj e) (F.obj y) (p+q) (F.push e y (p+q) (L.m rfl a b)))
             ((w.map F).map (right F)))) (n:=n)
           (by simp only [audit_seam_at_cut_weight,deg_append,deg_cons,deg_map]; omega))) := by
  unfold collapse
  have E : (glue F).m (a:=((right F).obj (F.obj e))) (b:=((right F).obj (F.obj d))) (c:=.inr (F.obj y))
        (rfl : p+q=p+q) ((right F).push (F.obj d) (F.obj y) p (F.push d y p a))
        ((right F).push (F.obj e) (F.obj d) q (F.push e d q b)) =
      (right F).push (F.obj e) (F.obj y) (p+q) (F.push e y (p+q) (L.m rfl a b)) := by
    change M.m (rfl : p+q=p+q) (F.push d y p a) (F.push e d q b) =
      F.push e y (p+q) (L.m rfl a b)
    exact (mul_map F rfl a b).symm
  rw [E]
  unfold Walk.Slot
  simp only [audit_seam_at_cut_weight]
  unfold twist
  split <;> split <;> split <;> split <;> first | omega | simp

#print axioms audit_original_prism_merge_left
#print axioms audit_original_prism_merge_right
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
