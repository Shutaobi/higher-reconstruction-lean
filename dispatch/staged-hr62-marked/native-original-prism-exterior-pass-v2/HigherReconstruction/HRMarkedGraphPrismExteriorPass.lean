import HigherReconstruction.HRMarkedGraphSeamPrism
import HigherReconstruction.DiagonalWalkLinear

/-!
# Nonprincipal outer faces of the original seam prism

If the first arrow is left of the seam, its actual front action
passes through the cut using the original functor. If the last
arrow is right of the seam, the genuine rear action does the
same. These are the pointwise rows to sum along all nonendpoint
cuts; the extreme cuts are handled separately.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z d : S} {p r m n : ℤ}
set_option maxHeartbeats 3900000
set_option maxRecDepth 7900

private theorem auditPrismTwistComp {G : Type*} [AddCommGroup G] (i j : ℤ) (a : G) :
    twist i (twist j a)=twist (i+j) a := by
  unfold twist
  split <;> split <;> split <;> first | omega | rw [neg_neg] | rfl

private theorem auditPrismTwistNeg {G : Type*} [AddCommGroup G] (i : ℤ) (a : G) :
    twist i (-a) = -twist i a := by
  unfold twist
  split <;> rfl

private theorem auditPrismTwistParity {G : Type*} [AddCommGroup G] (i j : ℤ)
    (e : i%2=j%2) (a : G) : twist i a=twist j a := by
  unfold twist
  rw [e]

theorem audit_prism_exterior_front_pass (f : TermsAt (glue F) r) (a : (L.hom y z).X p)
    (C : AuditLiteralCut L x y) (hm : C.pre.deg+C.tail.deg+(r-1)=m) (hn : p+m=n) :
    -twist ((p-1)+C.pre.deg)
      (front f (Walk.cons (L:=glue F) (y:=.inl y) (z:=.inl z) ((left F).push y z p a)
        (auditSeamAtCut F C)) (n:=n)
        (by rw [deg_cons,audit_seam_at_cut_weight]; omega)) =
      twist ((r-1)*(p-1)) (M.m hn (F.push y z p a) (auditSeamPrismPiece F f m C)) := by
  let W := auditSeamAtCut F C
  have hW : W.deg+r=m := by dsimp only [W]; rw [audit_seam_at_cut_weight]; omega
  have hfront : front f (Walk.cons (L:=glue F) (y:=.inl y) (z:=.inl z)
      ((left F).push y z p a) W) (n:=n) (by rw [deg_cons]; omega) =
      twist (r*(p-1)) (M.m hn (F.push y z p a) (f W hW)) := by
    rw [front_cons]
    exact congrArg (twist _) (mright f W ((left F).push y z p a))
  rw [hfront]
  unfold auditSeamPrismPiece
  have E : C.pre.deg+C.tail.deg-1+r=m := by omega
  rw [dif_pos E]
  change -twist ((p-1)+C.pre.deg) (twist (r*(p-1)) (M.m hn (F.push y z p a) (f W hW))) =
    twist ((r-1)*(p-1)) (M.m hn (F.push y z p a) (-twist C.pre.deg (f W hW)))
  rw [map_neg,twist_map,auditPrismTwistNeg,auditPrismTwistComp,auditPrismTwistComp]
  apply congrArg Neg.neg
  apply auditPrismTwistParity
  have E' : ((p-1)+C.pre.deg)+r*(p-1) = (r-1)*(p-1)+C.pre.deg+2*(p-1) := by ring
  rw [E']
  omega

theorem audit_prism_exterior_rear_pass (f : TermsAt (glue F) r) (a : (L.hom x d).X p)
    (C : AuditLiteralCut L d z) (hm : C.pre.deg+C.tail.deg+(r-1)=m) (hn : m+p=n) :
    -twist C.pre.deg
      (finalFace (L:=glue F) (x:=.inr (F.obj x)) (y:=.inr (F.obj d)) (z:=.inl z)
        f (auditSeamAtCut F C) ((right F).push (F.obj x) (F.obj d) p (F.push x d p a)) (n:=n)
        (by rw [audit_seam_at_cut_weight]; omega)) =
      -twist m (M.m hn (auditSeamPrismPiece F f m C) (F.push x d p a)) := by
  let W := auditSeamAtCut F C
  have hW : W.deg+r=m := by dsimp only [W]; rw [audit_seam_at_cut_weight]; omega
  have hrear : finalFace (L:=glue F) (x:=.inr (F.obj x)) (y:=.inr (F.obj d)) (z:=.inl z)
      f W ((right F).push (F.obj x) (F.obj d) p (F.push x d p a)) (n:=n) (by omega) =
      -twist (W.deg+r) (M.m hn (f W hW) (F.push x d p a)) := by
    unfold finalFace
    exact congrArg (fun b => -twist _ b) (mleft f W
      ((right F).push (F.obj x) (F.obj d) p (F.push x d p a)))
  rw [hrear]
  unfold auditSeamPrismPiece
  have E : C.pre.deg+C.tail.deg-1+r=m := by omega
  rw [dif_pos E]
  let A : (M.hom (F.obj d) (F.obj z)).X m →ₗ[k] (M.hom (F.obj x) (F.obj z)).X n :=
    (M.m hn).flip (F.push x d p a)
  let u := A (f W hW)
  change -twist C.pre.deg (-twist (W.deg+r) u) =
    -twist m (A (-twist C.pre.deg (f W hW)))
  calc
    _ = twist (C.pre.deg+(W.deg+r)) u := by
      rw [auditPrismTwistNeg, neg_neg, auditPrismTwistComp]
    _ = twist (m+C.pre.deg) u :=
      congrArg (fun i : ℤ => twist i u) (by omega)
    _ = _ := by
      rw [map_neg, twist_map, auditPrismTwistNeg, neg_neg, auditPrismTwistComp]

#print axioms audit_prism_exterior_front_pass
#print axioms audit_prism_exterior_rear_pass
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
