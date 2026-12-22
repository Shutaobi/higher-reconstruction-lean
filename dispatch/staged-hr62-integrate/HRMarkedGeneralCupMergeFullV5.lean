import HigherReconstruction.HRMarkedGeneralCupInputEventJoin
import HigherReconstruction.HRMarkedGeneralCupOneMergePartition
import HigherReconstruction.HRMarkedGeneralCupMergeLeftRow
import HigherReconstruction.HRMarkedGeneralCupMergeRightRow
import HigherReconstruction.HRMarkedGeneralCupMergeCutColumns

/-!
# Full compatibility of the original adjacent-merge input face

The next arrow must be present in the same factor. The exact first
cut after the marked arrow but before its neighbour contributes zero,
and the other cuts give the two complete adjacent-merge columns.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S} {p r s n : ℤ}
set_option maxHeartbeats 3100000
set_option maxRecDepth 7100

theorem audit_walk_cup_merge_slot_coefficient (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X p) (w : Walk L x d)
    (h : v.deg+(p-1+w.deg)+(r+s)+1=n) :
    auditLiteralSlotValue .merge (auditWalkCup (k:=k) (L:=L) f g) n
      (⟨d,y,p,v,a,w⟩ : AuditLiteralSlot L x z) =
    auditRightBySlot (auditRightMergeEventValue (k:=k) (L:=L) f g n)
      (⟨d,y,p,v,a,w⟩ : AuditLiteralSlot L x z) +
    auditLeftByNewSlot (auditLeftMergeEventValue (k:=k) (L:=L) f g n)
      (⟨d,y,p,v,a,w⟩ : AuditLiteralSlot L x z) := by
  cases w with
  | nil =>
    let A : AuditLiteralSlot L x z := ⟨x,y,p,v,a,.nil x⟩
    have hn : v.deg+(p-1+0)+(r+s)+1=n := h
    have H : auditLiteralSlotValue .merge (auditWalkCup (k:=k) (L:=L) f g) n A=0 := by
      unfold auditLiteralSlotValue
      have E : A.pre.deg+(A.gr-1+A.tail.deg)+(r+s)+1=n := hn
      rw [dif_pos E]
      rfl
    have R : auditRightBySlot (auditRightMergeEventValue (k:=k) (L:=L) f g n) A=0 :=
      audit_merge_right_row_empty_tail (k:=k) (L:=L) f g (.nil z) v a
    have N : auditLeftByNewSlot (auditLeftMergeEventValue (k:=k) (L:=L) f g n) A=0 :=
      audit_merge_left_row_empty_tail (k:=k) (L:=L) f g v a
    change auditLiteralSlotValue .merge (auditWalkCup (k:=k) (L:=L) f g) n A =
      auditRightBySlot (auditRightMergeEventValue (k:=k) (L:=L) f g n) A +
        auditLeftByNewSlot (auditLeftMergeEventValue (k:=k) (L:=L) f g n) A
    rw [H,R,N,zero_add]
  | @cons _ _ q b w =>
    let A : AuditLiteralSlot L x z := ⟨_,y,p,v,a,.cons b w⟩
    have hn : v.deg+(p-1+(q-1+w.deg))+(r+s)+1=n := h
    have hr : (Walk.nil (L:=L) z).deg+(v.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n := by
      rw [deg_nil,zero_add,hn]
    have h₁ : v.deg+((Walk.nil (L:=L) y).deg+(p-1+(q-1+w.deg)))+(r+s)+1=n := by
      rw [deg_nil,zero_add,hn]
    have hl : (v.deg+(p-1+(q-1+0)))+w.deg+(r+s)+1=n := by omega
    have H :
        auditLiteralSlotValue .merge (auditWalkCup (k:=k) (L:=L) f g) n A =
          collapse (auditWalkCup (k:=k) (L:=L) f g) v a b w hn := by
      have E : A.pre.deg+(A.gr-1+A.tail.deg)+(r+s)+1=n := hn
      unfold auditLiteralSlotValue
      rw [dif_pos E]
      rfl
    have R : auditMergeRightCupScanTo (k:=k) (L:=L) f g (.nil z) v a b w hr +
        auditMergeRightCupPiece (k:=k) (L:=L) f g v (.nil y) a b w h₁ =
      auditRightBySlot (auditRightMergeEventValue (k:=k) (L:=L) f g n) A :=
        audit_merge_right_scan_eq_event_row (k:=k) (L:=L) f g (.nil z) v a b w hr
    have N : auditLeftByNewSlot (auditLeftMergeEventValue (k:=k) (L:=L) f g n) A =
        auditMergeLeftCupScan (k:=k) (L:=L) f g v a b (.nil _) w hl :=
      audit_merge_left_row_cons_tail (k:=k) (L:=L) f g v a b w hl
    change auditLiteralSlotValue .merge (auditWalkCup (k:=k) (L:=L) f g) n A =
      auditRightBySlot (auditRightMergeEventValue (k:=k) (L:=L) f g n) A +
        auditLeftByNewSlot (auditLeftMergeEventValue (k:=k) (L:=L) f g n) A
    rw [H,audit_general_cup_one_merge_partition (k:=k) (L:=L) f g v a b w hn,R,← N]

theorem audit_general_walk_cup_merge_face
    (f : TermsAt L r) (g : TermsAt L s) (w : Walk L x z) (h : w.deg+(r+s)+1=n) :
    auditCupInputFace .merge (auditWalkCup (k:=k) (L:=L) f g) w (n:=n) (by omega) =
      auditWalkCup (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupInputFace .merge f) g w
        (n:=n) (by omega) +
      twist r (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupInputFace .merge g) w
        (n:=n) (by omega)) := by
  refine audit_walk_cup_input_face_of_literal_coefficients (k:=k) (L:=L) .merge f g w h
    (auditLeftMergeEventValue (k:=k) (L:=L) f g n)
    (auditRightMergeEventValue (k:=k) (L:=L) f g n) ?_
    (audit_left_merge_cut_column (k:=k) (L:=L) f g)
    (audit_right_merge_cut_column (k:=k) (L:=L) f g)
  intro A hm
  have H := audit_literal_slot_trace_weight (.nil z) w A hm
  rw [deg_nil,zero_add] at H
  rcases A with ⟨d,y,p,v,a,u⟩
  change v.deg+(p-1+u.deg)=w.deg at H
  exact audit_walk_cup_merge_slot_coefficient (k:=k) (L:=L) f g v a u (by omega)

#print axioms audit_walk_cup_merge_slot_coefficient
#print axioms audit_general_walk_cup_merge_face
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
