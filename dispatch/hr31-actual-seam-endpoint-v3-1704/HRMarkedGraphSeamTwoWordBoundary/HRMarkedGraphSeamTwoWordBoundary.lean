import HigherReconstruction.HRMarkedGraphSeamTwoCollapse
import HigherReconstruction.HRMarkedOriginalRhsTwoClosed

/-!
# Literal relative two-word boundary at the original graph seam

For a closed arrow a, compare the actual two words (a,t) and
(t,F(a)) with the same original unit seam. Their middle inputs
cancel with exactly the original degree sign. This is a closed
one-letter compatibility result, not the all-word homotopy.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y : S} {p r n : ℤ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

def auditSeamWordLeft (a : (L.hom x y).X p) : Walk (glue F) (.inr (F.obj x)) (.inl y) :=
  Walk.cons (L:=glue F) (y:=.inl x) (z:=.inl y) ((left F).push x y p a)
    (Walk.cons (L:=glue F) (y:=.inr (F.obj x)) (z:=.inl x) (seam F x).val
      (Walk.nil (L:=glue F) (.inr (F.obj x))))

def auditSeamWordRight (a : (L.hom x y).X p) : Walk (glue F) (.inr (F.obj x)) (.inl y) :=
  Walk.cons (L:=glue F) (y:=.inr (F.obj y)) (z:=.inl y) (seam F y).val
    (Walk.cons (L:=glue F) (y:=.inr (F.obj x)) (z:=.inr (F.obj y))
      ((right F).push (F.obj x) (F.obj y) p (F.push x y p a))
      (Walk.nil (L:=glue F) (.inr (F.obj x))))

theorem audit_seam_word_left_degree (a : (L.hom x y).X p) :
    (auditSeamWordLeft F a).deg = p-1+(0-1+0) := by
  simp only [auditSeamWordLeft,deg_cons,deg_nil]

theorem audit_seam_word_right_degree (a : (L.hom x y).X p) :
    (auditSeamWordRight F a).deg = 0-1+(p-1+0) := by
  simp only [auditSeamWordRight,deg_cons,deg_nil]

def auditSeamOuterLeft (f : TermsAt (glue F) r) (a : (L.hom x y).X p)
    (h : (p-1)+(-1)+r+1=n) : ((glue F).hom (.inr (F.obj x)) (.inl y)).X n :=
  front f (auditSeamWordLeft F a) (n:=n) (by rw [audit_seam_word_left_degree]; omega) +
    finalFace f (Walk.cons (L:=glue F) (y:=.inl x) (z:=.inl y) ((left F).push x y p a)
      (Walk.nil (L:=glue F) (.inl x))) (seam F x).val
      (n:=n) (by rw [deg_cons,deg_nil]; omega)

def auditSeamOuterRight (f : TermsAt (glue F) r) (a : (L.hom x y).X p)
    (h : (p-1)+(-1)+r+1=n) : ((glue F).hom (.inr (F.obj x)) (.inl y)).X n :=
  front f (auditSeamWordRight F a) (n:=n) (by rw [audit_seam_word_right_degree]; omega) +
    finalFace (L:=glue F) (x:=.inr (F.obj x)) (y:=.inr (F.obj y)) (z:=.inl y) f
      (Walk.cons (L:=glue F) (y:=.inr (F.obj y)) (z:=.inl y) (seam F y).val
      (Walk.nil (L:=glue F) (.inr (F.obj y))))
      ((right F).push (F.obj x) (F.obj y) p (F.push x y p a))
      (n:=n) (by rw [deg_cons,deg_nil]; omega)

private theorem auditSeamTwistAdd {D : Type*} [AddCommGroup D] (p : ℤ) (a b : D) :
    twist p (a+b)=twist p a+twist p b := by
  unfold twist
  split <;> simp [add_comm]

theorem audit_actual_seam_closed_two_word_boundary
    (c : Walk.Cycle (glue F) r) (a : (L.hom x y).X p)
    (ha : (L.hom x y).d p a=0)
    (h : (p-1)+(-1)+r+1=n) :
    rhs c.terms (auditSeamWordLeft F a) (n:=n) (by rw [audit_seam_word_left_degree]; omega) -
      twist p (rhs c.terms (auditSeamWordRight F a) (n:=n)
        (by rw [audit_seam_word_right_degree]; omega)) =
    auditSeamOuterLeft F c.terms a h - twist p (auditSeamOuterRight F c.terms a h) := by
  have hb : (M.hom (F.obj x) (F.obj y)).d p (F.push x y p a)=0 := by
    rw [← deriv_map F a,ha,map_zero]
  have hAL : ((glue F).hom (.inl x) (.inl y)).d p ((left F).push x y p a)=0 := ha
  have hAR : ((glue F).hom (.inr (F.obj x)) (.inr (F.obj y))).d p
      ((right F).push (F.obj x) (F.obj y) p (F.push x y p a))=0 := hb
  have hL : (p-1+(0-1+0))+r+1=n := by omega
  have hR : (0-1+(p-1+0))+r+1=n := by omega
  have H := audit_original_rhs_two_closed_letters (L:=glue F) c.terms c.linear
    (x:=.inr (F.obj x)) (d:=.inl x) (z:=.inl y) (p:=p) (q:=0) (n:=n)
    ((left F).push x y p a) (seam F x).val hAL (seam F x).property hL
  have J := audit_original_rhs_two_closed_letters (L:=glue F) c.terms c.linear
    (x:=.inr (F.obj x)) (d:=.inr (F.obj y)) (z:=.inl y) (p:=0) (q:=p) (n:=n)
    (seam F y).val ((right F).push (F.obj x) (F.obj y) p (F.push x y p a))
    (seam F y).property hAR hR
  unfold auditSeamOuterLeft auditSeamOuterRight auditSeamWordLeft auditSeamWordRight
  rw [H,J]
  simp only [auditSeamTwistAdd]
  rw [audit_graph_seam_two_signed_collapse F c.terms a h]
  abel

#print axioms audit_seam_word_left_degree
#print axioms audit_seam_word_right_degree
#print axioms audit_actual_seam_closed_two_word_boundary
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
