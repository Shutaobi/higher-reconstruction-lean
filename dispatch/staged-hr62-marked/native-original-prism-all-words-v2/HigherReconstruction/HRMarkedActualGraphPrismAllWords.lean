import HigherReconstruction.HRMarkedGraphPrismRelativeScan
import HigherReconstruction.HRMarkedGraphPrismOutput
import HigherReconstruction.HRMarkedWalkLastShape

/-!
# Actual all-word closed graph seam comparison

The same unmodified original word is used for the signed output
differential and the four input/exterior face families. The pure
columns join by the exact original finite traces, and the mixed
columns cancel on the same physical seam. This is the coefficient
identity needed before reading the marked native comparison.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x z : S} {r m n : ℤ}
set_option maxHeartbeats 5400000
set_option maxRecDepth 8700

def auditPrismRhsCut (f : TermsAt (glue F) r) (n : ℤ) (C : AuditLiteralCut L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  if H : C.pre.deg+C.tail.deg+r=n then
    -twist C.pre.deg (rhs f (auditSeamAtCut F C) (n:=n)
      (by rw [audit_seam_at_cut_weight]; omega))
  else 0

theorem audit_prism_rhs_cut_four_faces (f : TermsAt (glue F) r)
    (C : AuditLiteralCut L x z) (h : C.pre.deg+C.tail.deg+r=n) :
    auditPrismRhsCut F f n C =
      auditPrismFrontCut F f n C + auditPrismUnaryCut F f n C +
        auditPrismMergeCut F f n C + auditPrismRearCut F f n C := by
  unfold auditPrismRhsCut auditPrismFrontCut auditPrismUnaryCut auditPrismMergeCut auditPrismRearCut
  simp only [dif_pos h]
  have hW : (auditSeamAtCut F C).deg+r+1=n := by rw [audit_seam_at_cut_weight]; omega
  rw [audit_rhs_real_face_partition (k:=k) (L:=glue F) f (auditSeamAtCut F C) hW]
  unfold auditCupRear
  simp only [audit_cup_twist_add]
  abel

private theorem auditPrismFullSumAdd {A G : Type*} [AddCommMonoid G] (xs : List A) (f g : A → G) :
    (xs.map (fun a => f a+g a)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a w ih => simp only [List.map_cons,List.sum_cons,ih]; abel

theorem audit_prism_rhs_cut_total_partition (f : TermsAt (glue F) r)
    (w : Walk L x z) (h : w.deg+r=n) :
    ((audit_literal_cut_trace (.nil z) w).map (auditPrismRhsCut F f n)).sum =
      ((audit_literal_cut_trace (.nil z) w).map (auditPrismFrontCut F f n)).sum +
      ((audit_literal_cut_trace (.nil z) w).map (auditPrismUnaryCut F f n)).sum +
      ((audit_literal_cut_trace (.nil z) w).map (auditPrismMergeCut F f n)).sum +
      ((audit_literal_cut_trace (.nil z) w).map (auditPrismRearCut F f n)).sum := by
  rw [← auditPrismFullSumAdd,← auditPrismFullSumAdd,← auditPrismFullSumAdd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro C hC
  have E := audit_literal_cut_trace_weight (.nil z) w C hC
  rw [deg_nil,zero_add] at E
  exact audit_prism_rhs_cut_four_faces F f C (by rw [E,h])

theorem audit_prism_closed_output_rhs_sum (c : Walk.Cycle (glue F) r)
    (w : Walk L x z) (h : w.deg+(r-1)=m) :
    (M.hom (F.obj x) (F.obj z)).d m (auditSeamPrism F c.terms w m) =
      ((audit_literal_cut_trace (.nil z) w).map (auditPrismRhsCut F c.terms (m+1))).sum := by
  rw [audit_seam_prism_output_diff]
  unfold auditSeamPrism
  apply congrArg List.sum
  apply List.map_congr_left
  intro C hC
  have E := audit_literal_cut_trace_weight (.nil z) w C hC
  rw [deg_nil,zero_add] at E
  have hn : C.pre.deg+C.tail.deg+r=m+1 := by rw [E]; omega
  have h₁ : C.pre.deg+C.tail.deg-1+(r+1)=m+1 := by omega
  have hw : (auditSeamAtCut F C).deg+r=m := by rw [audit_seam_at_cut_weight,E]; omega
  unfold auditSeamPrismPiece auditPrismRhsCut
  rw [dif_pos h₁,dif_pos hn]
  exact congrArg (fun a => -twist C.pre.deg a)
    ((audit_cup_output_diff_at (k:=k) (L:=glue F) c.terms (auditSeamAtCut F C) hw).trans
      (c.cycle (auditSeamAtCut F C) hw))

theorem audit_prism_rear_cut_total (f : TermsAt (glue F) r)
    (w : Walk L x z) (h : w.deg+r=n) :
    ((audit_literal_cut_trace (.nil z) w).map (auditPrismRearCut F f n)).sum =
      ((audit_literal_slot_trace (.nil z) w).map (auditPrismRearRelativeSlot F f n)).sum +
        twist r (F.push x z n (f (w.map (left F)) (n:=n) (by rw [deg_map,h]))) := by
  cases auditLastShape w with
  | nil =>
    change auditPrismRearCut F f n (⟨x,.nil x,.nil x⟩ : AuditLiteralCut L x x)+0 = 0+_
    rw [add_zero,zero_add,audit_prism_rear_terminal_cut F f (.nil x) h]
  | @snoc y z p u a =>
    rw [audit_prism_rear_cut_sum_snoc F f u a h,audit_prism_relative_rear_snoc F f (.nil z) u a (by rw [deg_nil,zero_add,h])]
    rfl

private theorem auditPrismTotalTwistSub {G : Type*} [AddCommGroup G] (r : ℤ) (a b : G) :
    twist r (a-b)=twist r a-twist r b := by
  unfold twist
  split <;> simp [sub_eq_add_neg,add_comm]

theorem audit_actual_graph_prism_closed_all_words (c : Walk.Cycle (glue F) r)
    (w : Walk L x z) (h : w.deg+(r-1)=m) :
    let V := (M.hom (F.obj x) (F.obj z)).X (m+1)
    let a : V := F.push x z (m+1) (c.terms (w.map (left F)) (n:=m+1) (by rw [deg_map]; omega))
    let b : V := c.terms ((w.map F).map (right F)) (n:=m+1) (by rw [deg_map,deg_map]; omega)
    (M.hom (F.obj x) (F.obj z)).d m (auditSeamPrism F c.terms w m) -
      auditAlongRhs F (auditPrismRelative F c.terms) w (n:=m+1) (by omega) =
        twist r (a-b) := by
  dsimp only
  have h' : w.deg+r=m+1 := by omega
  rw [audit_prism_closed_output_rhs_sum F c w h,audit_prism_rhs_cut_total_partition F c.terms w h',
    audit_prism_front_cut_sum F c.terms w h',audit_prism_unary_total F c.terms c.linear w h',
    audit_prism_merge_total F c.terms w h',audit_prism_rear_cut_total F c.terms w h']
  unfold auditAlongRhs
  rw [audit_prism_along_scan_trace F c.terms (.nil z) w (n:=m+1) (by rw [deg_nil,zero_add,h']),
    auditPrismTotalTwistSub]
  abel

#print axioms audit_prism_rhs_cut_four_faces
#print axioms audit_prism_rhs_cut_total_partition
#print axioms audit_prism_closed_output_rhs_sum
#print axioms audit_prism_rear_cut_total
#print axioms audit_actual_graph_prism_closed_all_words
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
