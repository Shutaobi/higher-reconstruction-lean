import HigherReconstruction.HRMarkedGraphPrismFrontSum
import HigherReconstruction.HRMarkedGeneralCupRearRead
import HigherReconstruction.HRMarkedGeneralCupCutTraceAppendOne

/-!
# The entire original cut sum of rear faces

Appending an actual last arrow extends every old cut to the right
of its seam and adds exactly the terminal cut. The extended old
cuts are the genuine right action on the prism of the prefix;
the terminal seam acts by the true left marked restriction.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x z d : S} {p r n : ℤ}
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000

def auditPrismRearCut (f : TermsAt (glue F) r) (n : ℤ) (C : AuditLiteralCut L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  if H : C.pre.deg+C.tail.deg+r=n then
    -twist C.pre.deg (auditCupRear (k:=k) (L:=glue F) f (auditSeamAtCut F C) (n:=n)
      (by rw [audit_seam_at_cut_weight]; omega))
  else 0

private theorem auditPrismRearWordCongr (f : TermsAt (glue F) r)
    {i j : S ⊕ T} {a b : Walk (glue F) i j}
    {ha : a.deg+(r+1)=n} {hb : b.deg+(r+1)=n} (H : a=b) :
    auditCupRear (k:=k) (L:=glue F) f a ha = auditCupRear (k:=k) (L:=glue F) f b hb := by
  subst b
  rfl

theorem audit_prism_rear_terminal_cut (f : TermsAt (glue F) r) (u : Walk L x z)
    (h : u.deg+r=n) :
    auditPrismRearCut F f n (⟨x,u,.nil x⟩ : AuditLiteralCut L x z) =
      twist r (F.push x z n (f (u.map (left F)) (n:=n) (by rw [deg_map,h]))) := by
  unfold auditPrismRearCut
  have E : u.deg+(Walk.nil (L:=L) x).deg+r=n := by rw [deg_nil,add_zero,h]
  rw [dif_pos E]
  change -twist u.deg (auditCupRear (k:=k) (L:=glue F) f
    ((u.map (left F)).append (.cons (seam F x).val (Walk.nil (L:=glue F) (.inr (F.obj x)))))
    (n:=n) (by rw [deg_append,deg_map,deg_cons,deg_nil]; omega)) = _
  rw [audit_cup_rear_appended_one]
  exact audit_original_graph_prism_terminal_exterior F f u h

theorem audit_prism_rear_cut_sum_snoc (f : TermsAt (glue F) r) (u : Walk L d z)
    (a : (L.hom x d).X p) (h : (u.append (.cons a (.nil x))).deg+r=n) :
    ((audit_literal_cut_trace (.nil z) (u.append (.cons a (.nil x)))).map (auditPrismRearCut F f n)).sum =
      auditAlongFinal F (auditPrismRelative F f) u a (n:=n) (by rw [deg_append,deg_cons,deg_nil] at h; omega) +
        twist r (F.push x z n (f ((u.append (.cons a (.nil x))).map (left F)) (n:=n) (by rw [deg_map,h]))) := by
  let W := Walk.cons a (.nil x)
  let m := u.deg+(r-1)
  have hn : m+p=n := by dsimp only [m]; rw [deg_append,deg_cons,deg_nil] at h; omega
  let A : (M.hom (F.obj d) (F.obj z)).X m →ₗ[k] (M.hom (F.obj x) (F.obj z)).X n :=
    (M.m hn).flip (F.push x d p a)
  let fs := fun C : AuditLiteralCut L d z => auditSeamPrismPiece F f m C
  let gs := fun C : AuditLiteralCut L d z => auditPrismRearCut F f n (C.after W)
  let kk := fun c : (M.hom (F.obj d) (F.obj z)).X m => -twist m (A c)
  have pt : ∀ C ∈ audit_literal_cut_trace (.nil z) u, gs C = kk (fs C) := by
    intro C hc
    have hC := audit_literal_cut_trace_weight (.nil z) u C hc
    rw [deg_nil,zero_add] at hC
    have hm : C.pre.deg+C.tail.deg+(r-1)=m := by rw [hC]
    let B := C.after W
    have hB : B.pre.deg+B.tail.deg+r=n := by
      change C.pre.deg+(C.tail.append W).deg+r=n
      dsimp only [W]
      rw [deg_append,deg_cons,deg_nil]
      omega
    let ar := (right F).push (F.obj x) (F.obj d) p (F.push x d p a)
    let V := Walk.cons (L:=glue F) (y:=.inr (F.obj x)) (z:=.inr (F.obj d)) ar
      (Walk.nil (L:=glue F) (.inr (F.obj x)))
    have hword : auditSeamAtCut F B = (auditSeamAtCut F C).append V := by
      dsimp only [B,W,V,ar]
      simp only [AuditLiteralCut.after,auditSeamAtCut,map_append,map_cons,map_nil,
        audit_cup_slot_append_assoc,append_cons]
      rfl
    have E : auditCupRear (k:=k) (L:=glue F) f (auditSeamAtCut F B) (n:=n)
          (by rw [audit_seam_at_cut_weight]; omega) =
        auditCupRear (k:=k) (L:=glue F) f ((auditSeamAtCut F C).append V) (n:=n)
          (by dsimp only [V]; rw [deg_append,deg_cons,deg_nil,audit_seam_at_cut_weight]; omega) :=
      auditPrismRearWordCongr F f hword
    change auditPrismRearCut F f n B=kk (fs C)
    unfold auditPrismRearCut
    rw [dif_pos hB,E]
    change -twist C.pre.deg (auditCupRear (k:=k) (L:=glue F) f
      ((auditSeamAtCut F C).append (.cons ar (Walk.nil (L:=glue F) (.inr (F.obj x))))) (n:=n) _) = _
    rw [audit_cup_rear_appended_one]
    exact audit_prism_exterior_rear_pass F f a C hm hn
  have T := audit_literal_cut_fold_transport (audit_literal_cut_trace (.nil z) u) fs gs kk
    (by simp [kk,A,DiagonalEnriched.twist_zero])
    (fun a b => by rw [show kk (a+b)=-twist m (A (a+b)) from rfl,map_add,audit_cup_twist_add]
                   simp [kk,add_comm]) pt
  rw [audit_literal_cut_trace_append_one,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.map_map]
  change ((audit_literal_cut_trace (.nil z) u).map gs).sum +
    auditPrismRearCut F f n (⟨x,u.append W,.nil x⟩ : AuditLiteralCut L x z) = _
  rw [T,audit_prism_rear_terminal_cut F f (u.append W) h]
  rfl

#print axioms audit_prism_rear_terminal_cut
#print axioms audit_prism_rear_cut_sum_snoc
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
