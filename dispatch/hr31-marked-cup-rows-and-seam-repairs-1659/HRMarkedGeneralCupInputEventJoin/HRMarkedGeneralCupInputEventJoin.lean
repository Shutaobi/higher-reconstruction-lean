import HigherReconstruction.HRMarkedGeneralCupLeftInterchange
import HigherReconstruction.HRMarkedGeneralCupRightInterchange
import HigherReconstruction.HRMarkedGeneralCupCutLinear
import HigherReconstruction.HRMarkedGeneralCupCutMember

/-!
# A complete typed double-sum bridge for original input faces

To use this bridge one must identify the actual coefficient in each
original slot, and the two columns of the actual cup cut. Then the
two literal event interchanges give the original full face scan.
No reduction to a one-object bar or substitute cochain appears.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x z : S} {r s n : ℤ}
set_option maxHeartbeats 2800000
set_option maxRecDepth 6900

private theorem faceSumMapAdd {E M : Type*} [AddCommMonoid M]
    (xs : List E) (F G : E → M) :
    (xs.map (fun e => F e+G e)).sum = (xs.map F).sum+(xs.map G).sum := by
  induction xs with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact add_add_add_comm (F e) (G e) (List.map F es).sum (List.map G es).sum

theorem audit_walk_cup_input_event_join {M : Type*} [AddCommMonoid M]
    (w : Walk L x z) (F : AuditLiteralSlot L x z → M)
    (KL : AuditLeftCupEvent L x z → M) (KR : AuditRightCupEvent L x z → M)
    (hs : ∀ A ∈ audit_literal_slot_trace (.nil z) w,
      F A = auditRightBySlot KR A + auditLeftByNewSlot KL A) :
    ((audit_literal_slot_trace (.nil z) w).map F).sum =
      ((audit_literal_cut_trace (.nil z) w).map (auditLeftByCut KL)).sum +
        ((audit_literal_cut_trace (.nil z) w).map (auditRightByCut KR)).sum := by
  have he := audit_literal_cut_fold_transport
    (audit_literal_slot_trace (.nil z) w) (fun A => auditRightBySlot KR A + auditLeftByNewSlot KL A)
    F (fun a : M => a) rfl (fun _ _ => rfl) hs
  have hL := audit_left_cup_sum_interchange (k:=k) (L:=L) KL (.nil z) w
  change ((audit_literal_cut_trace (.nil z) w).map (auditLeftByCut KL)).sum =
    0+((audit_literal_slot_trace (.nil z) w).map (auditLeftByNewSlot KL)).sum at hL
  rw [zero_add] at hL
  rw [he,faceSumMapAdd,hL,audit_right_cup_sum_interchange (k:=k) (L:=L) KR w]
  exact add_comm _ _

theorem audit_walk_cup_input_face_of_literal_coefficients
    (kind : AuditInputFace) (f : TermsAt L r) (g : TermsAt L s)
    (w : Walk L x z) (h : w.deg+(r+s)+1=n)
    (KL : AuditLeftCupEvent L x z → (L.hom x z).X n)
    (KR : AuditRightCupEvent L x z → (L.hom x z).X n)
    (hslot : ∀ A ∈ audit_literal_slot_trace (.nil z) w,
      auditLiteralSlotValue kind (auditWalkCup (k:=k) (L:=L) f g) n A =
        auditRightBySlot KR A + auditLeftByNewSlot KL A)
    (hleft : ∀ (C : AuditLiteralCut L x z) (e : C.pre.deg+C.tail.deg+(r+1+s)=n),
      auditLeftByCut KL C = auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s)
        (auditCupInputFace kind f) g C.pre C.tail e)
    (hright : ∀ (C : AuditLiteralCut L x z) (e : C.pre.deg+C.tail.deg+(r+(s+1))=n),
      auditRightByCut KR C = twist r (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1)
        f (auditCupInputFace kind g) C.pre C.tail e)) :
    auditCupInputFace kind (auditWalkCup (k:=k) (L:=L) f g) w (n:=n) (by omega) =
      auditWalkCup (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupInputFace kind f) g w
        (n:=n) (by omega) +
      twist r (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupInputFace kind g) w
        (n:=n) (by omega)) := by
  let xs := audit_literal_cut_trace (.nil z) w
  have h₀ : (Walk.nil (L:=L) z).deg+w.deg+(r+s)+1=n := by rw [deg_nil,zero_add,h]
  have hL : (Walk.nil (L:=L) z).deg+w.deg+(r+1+s)=n := by omega
  have hR : (Walk.nil (L:=L) z).deg+w.deg+(r+(s+1))=n := by omega
  have HL : (xs.map (auditLeftByCut KL)).sum =
      auditCupScan (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupInputFace kind f) g (.nil z) w hL := by
    rw [audit_cup_scan_eq_literal_trace (k:=k) (L:=L) (r:=r+1) (s:=s)
      (auditCupInputFace kind f) g (.nil z) w hL]
    refine audit_literal_cut_fold_transport xs
      (auditLiteralCutValue (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupInputFace kind f) g n)
      (auditLeftByCut KL) (fun a : (L.hom x z).X n => a) rfl (fun _ _ => rfl) ?_
    intro C hm
    have e := audit_literal_cut_trace_weight (.nil z) w C hm
    have E : C.pre.deg+C.tail.deg+(r+1+s)=n := by omega
    rw [hleft C E]
    unfold auditLiteralCutValue
    rw [dif_pos E]
  have HR : (xs.map (auditRightByCut KR)).sum =
      twist r (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupInputFace kind g) (.nil z) w hR) := by
    rw [audit_cup_scan_eq_literal_trace (k:=k) (L:=L) (r:=r) (s:=s+1)
      f (auditCupInputFace kind g) (.nil z) w hR]
    refine audit_literal_cut_fold_transport xs
      (auditLiteralCutValue (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupInputFace kind g) n)
      (auditRightByCut KR) (fun a : (L.hom x z).X n => twist r a) (DiagonalEnriched.twist_zero r)
      (audit_cup_twist_add r) ?_
    intro C hm
    have e := audit_literal_cut_trace_weight (.nil z) w C hm
    have E : C.pre.deg+C.tail.deg+(r+(s+1))=n := by omega
    rw [hright C E]
    unfold auditLiteralCutValue
    rw [dif_pos E]
  change auditFaceScan (k:=k) (L:=L) kind (auditWalkCup (k:=k) (L:=L) f g) (.nil z) w h₀ =
    auditCupScan (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupInputFace kind f) g (.nil z) w hL +
      twist r (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupInputFace kind g) (.nil z) w hR)
  rw [audit_face_scan_eq_literal_trace (k:=k) (L:=L) kind
      (auditWalkCup (k:=k) (L:=L) f g) (.nil z) w h₀,
    audit_walk_cup_input_event_join (k:=k) (L:=L) w _ KL KR hslot, HL, HR]

#print axioms audit_walk_cup_input_event_join
#print axioms audit_walk_cup_input_face_of_literal_coefficients
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
