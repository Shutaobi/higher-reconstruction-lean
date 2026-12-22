import HigherReconstruction.HRMarkedGraphSeamTwoCollapse
import HigherReconstruction.HRMarkedOriginalRhsTwoClosed

/-!
# Literal relative two-word boundary at the original graph seam

For a closed arrow a, compare the actual two words (a,t) and
(t,F(a)) with the same original unit seam. Their middle inputs
cancel with the correct degree sign. The result is the first
nontrivial seam relation for a closed graph cochain, not a claimed
all-word comparison or identification with an auxiliary map.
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
  .cons (y:=.inl x) a (.cons (seam F x).val (.nil (.inr (F.obj x))))

def auditSeamWordRight (a : (L.hom x y).X p) : Walk (glue F) (.inr (F.obj x)) (.inl y) :=
  .cons (y:=.inr (F.obj y)) (seam F y).val (.cons (F.push x y p a) (.nil (.inr (F.obj x))))

def auditSeamOuterLeft (f : TermsAt (glue F) r) (a : (L.hom x y).X p)
    (h : (p-1)+(-1)+r+1=n) : ((glue F).hom (.inr (F.obj x)) (.inl y)).X n :=
  front f (auditSeamWordLeft F a) (n:=n) (by change p-1+(0-1+0)+r+1=n; omega) +
    finalFace f (.cons (y:=.inl x) a (.nil (.inl x))) (seam F x).val
      (n:=n) (by rw [deg_cons,deg_nil]; omega)

def auditSeamOuterRight (f : TermsAt (glue F) r) (a : (L.hom x y).X p)
    (h : (p-1)+(-1)+r+1=n) : ((glue F).hom (.inr (F.obj x)) (.inl y)).X n :=
  front f (auditSeamWordRight F a) (n:=n) (by change 0-1+(p-1+0)+r+1=n; omega) +
    finalFace f (.cons (seam F y).val (.nil (.inr (F.obj y)))) (F.push x y p a)
      (n:=n) (by rw [deg_cons,deg_nil]; omega)

private theorem auditSeamTwistAdd {D : Type*} [AddCommGroup D] (p : ℤ) (a b : D) :
    twist p (a+b)=twist p a+twist p b := by
  unfold twist
  split <;> simp

theorem audit_actual_seam_closed_two_word_boundary
    (c : Walk.Cycle (glue F) r) (a : (L.hom x y).X p)
    (ha : (L.hom x y).d p a=0)
    (h : (p-1)+(-1)+r+1=n) :
    rhs c.terms (auditSeamWordLeft F a) (n:=n) (by change p-1+(0-1+0)+r+1=n; omega) -
      twist p (rhs c.terms (auditSeamWordRight F a) (n:=n)
        (by change 0-1+(p-1+0)+r+1=n; omega)) =
    auditSeamOuterLeft F c.terms a h - twist p (auditSeamOuterRight F c.terms a h) := by
  have hb : (M.hom (F.obj x) (F.obj y)).d p (F.push x y p a)=0 := by
    rw [← deriv_map F a,ha,map_zero]
  have hL : (p-1+(0-1+0))+r+1=n := by omega
  have hR : (0-1+(p-1+0))+r+1=n := by omega
  have H := audit_original_rhs_two_closed_letters (L:=glue F) c.terms c.linear
    (d:=.inl x) a (seam F x).val ha (seam F x).property hL
  have J := audit_original_rhs_two_closed_letters (L:=glue F) c.terms c.linear
    (d:=.inr (F.obj y)) (seam F y).val (F.push x y p a) (seam F y).property hb hR
  change rhs c.terms (.cons a (.cons (seam F x).val (.nil (.inr (F.obj x))))) hL -
      twist p (rhs c.terms (.cons (seam F y).val (.cons (F.push x y p a) (.nil (.inr (F.obj x))))) hR) = _
  rw [H,J,auditSeamTwistAdd,auditSeamTwistAdd,audit_graph_seam_two_signed_collapse F c.terms a h]
  unfold auditSeamOuterLeft auditSeamOuterRight auditSeamWordLeft auditSeamWordRight
  rw [auditSeamTwistAdd]
  abel

#print axioms audit_actual_seam_closed_two_word_boundary
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
