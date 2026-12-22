import HigherReconstruction.HRMarkedGeneralCupInputEventJoin
import HigherReconstruction.HRMarkedGeneralCupOneUnaryPartition
import HigherReconstruction.HRMarkedGeneralCupUnaryLeftRow
import HigherReconstruction.HRMarkedGeneralCupUnaryRightRow
import HigherReconstruction.HRMarkedGeneralCupUnaryCutColumns

/-!
# Full real unary input-face compatibility of the original Walk cup

After identifying the three cut portions at one marked arrow, the
actual typed interchanges give the two columns of the original cup.
The usual signs are already in the explicit components. This is
only the unary input face, not the entire differential.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x z : S} {r s n : ℤ}
set_option maxHeartbeats 2800000
set_option maxRecDepth 6900

theorem audit_walk_cup_unary_slot_coefficient
    (f : TermsAt L r) (g : TermsAt L s)
    (A : AuditLiteralSlot L x z) (h : A.pre.deg+(A.gr-1+A.tail.deg)+(r+s)+1=n) :
    auditLiteralSlotValue .unary (auditWalkCup (k:=k) (L:=L) f g) n A =
      auditRightBySlot (auditRightUnaryEventValue (k:=k) (L:=L) f g n) A +
        auditLeftByNewSlot (auditLeftUnaryEventValue (k:=k) (L:=L) f g n) A := by
  have hr : (Walk.nil (L:=L) z).deg+(A.pre.deg+(A.gr-1+A.tail.deg))+(r+s)+1=n := by
    rw [deg_nil,zero_add,h]
  have h₁ : A.pre.deg+((Walk.nil (L:=L) A.dst).deg+(A.gr-1+A.tail.deg))+(r+s)+1=n := by
    rw [deg_nil,zero_add,h]
  have hl : (A.pre.deg+(A.gr-1+(Walk.nil (L:=L) A.src).deg))+A.tail.deg+(r+s)+1=n := by
    rw [deg_nil]
    omega
  have read :
      auditLiteralSlotValue .unary (auditWalkCup (k:=k) (L:=L) f g) n A =
        inside (auditWalkCup (k:=k) (L:=L) f g) A.pre A.arrow A.tail h := by
    unfold auditLiteralSlotValue
    rw [dif_pos h]
    rfl
  have R :
      auditUnaryRightCupScanTo (k:=k) (L:=L) f g (.nil z) A.pre A.arrow A.tail hr +
        auditUnaryRightCupPiece (k:=k) (L:=L) f g A.pre (.nil A.dst) A.arrow A.tail h₁ =
      auditRightBySlot (auditRightUnaryEventValue (k:=k) (L:=L) f g n) A :=
    audit_unary_right_scan_eq_event_row (k:=k) (L:=L) f g (.nil z) A.pre A.arrow A.tail hr
  have Lh :
      auditUnaryLeftCupScan (k:=k) (L:=L) f g A.pre A.arrow (.nil A.src) A.tail hl =
      auditLeftByNewSlot (auditLeftUnaryEventValue (k:=k) (L:=L) f g n) A :=
    audit_unary_left_scan_eq_event_row (k:=k) (L:=L) f g A.pre A.arrow (.nil A.src) A.tail hl
  rw [read,audit_general_cup_one_unary_partition (k:=k) (L:=L) f g A.pre A.arrow A.tail h,R,Lh]

theorem audit_general_walk_cup_unary_face
    (f : TermsAt L r) (g : TermsAt L s) (w : Walk L x z) (h : w.deg+(r+s)+1=n) :
    auditCupInputFace .unary (auditWalkCup (k:=k) (L:=L) f g) w (n:=n) (by omega) =
      auditWalkCup (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupInputFace .unary f) g w
        (n:=n) (by omega) +
      twist r (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupInputFace .unary g) w
        (n:=n) (by omega)) := by
  refine audit_walk_cup_input_face_of_literal_coefficients (k:=k) (L:=L) .unary f g w h
    (auditLeftUnaryEventValue (k:=k) (L:=L) f g n)
    (auditRightUnaryEventValue (k:=k) (L:=L) f g n) ?_
    (audit_left_unary_cut_column (k:=k) (L:=L) f g)
    (audit_right_unary_cut_column (k:=k) (L:=L) f g)
  intro A hm
  have H := audit_literal_slot_trace_weight (.nil z) w A hm
  rw [deg_nil,zero_add] at H
  exact audit_walk_cup_unary_slot_coefficient (k:=k) (L:=L) f g A (by omega)

#print axioms audit_walk_cup_unary_slot_coefficient
#print axioms audit_general_walk_cup_unary_face
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
