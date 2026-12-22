import HigherReconstruction.HRMarkedGeneralCupSignedEventValues
import HigherReconstruction.HRMarkedGeneralCupCutLinear
import HigherReconstruction.HRMarkedGeneralCupSlotMember

/-!
# Both exact cut-first columns of the unary differential face

At a fixed original cup cut the marked event is a literal member of
one original factor, so its degree agrees with that factor. Apply
the actual Table product and its actual signs to the full input scan.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S} {r s n : ℤ}
set_option maxHeartbeats 2700000
set_option maxRecDepth 6900

private theorem unaryLeftPieceAtDegree (f : TermsAt L r) (g : TermsAt L s)
    (A : AuditLiteralSlot L y z) (w : Walk L x y) {ell : ℤ}
    (e : A.pre.deg+(A.gr-1+A.tail.deg)=ell)
    (h : ell+w.deg+(r+1+s)=n) :
    auditUnaryLeftCupPiece (k:=k) (L:=L) f g A.pre A.arrow A.tail w
      (by omega) =
      twist (s*ell) (L.m (show (ell+r+1)+(w.deg+s)=n by omega)
        (inside f A.pre A.arrow A.tail (n:=ell+r+1) (by omega)) (g w rfl)) := by
  subst ell
  rfl

private theorem unaryRightPieceAtDegree (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (A : AuditLiteralSlot L x y) {ell : ℤ}
    (e : A.pre.deg+(A.gr-1+A.tail.deg)=ell)
    (h : v.deg+ell+(r+(s+1))=n) :
    auditUnaryRightCupPiece (k:=k) (L:=L) f g v A.pre A.arrow A.tail
      (by omega) =
      twist r (twist ((s+1)*v.deg) (L.m (show (v.deg+r)+(ell+s+1)=n by omega)
        (f v rfl) (inside g A.pre A.arrow A.tail (n:=ell+s+1) (by omega)))) := by
  subst ell
  rfl

theorem audit_left_unary_cut_column (f : TermsAt L r) (g : TermsAt L s)
    (C : AuditLiteralCut L x z) (h : C.pre.deg+C.tail.deg+(r+1+s)=n) :
    auditLeftByCut (auditLeftUnaryEventValue (k:=k) (L:=L) f g n) C =
      auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupInputFace .unary f) g C.pre C.tail h := by
  change ((audit_literal_slot_trace (.nil z) C.pre).map
    (fun A => auditLeftUnaryEventValue (k:=k) (L:=L) f g n (A.withRight C.tail))).sum = _
  refine (audit_literal_cut_fold_transport _
    (auditLiteralSlotValue .unary f (C.pre.deg+r+1)) _
    (auditLeftCutApply (k:=k) (L:=L) (r:=r) g C h)
    (audit_left_cut_apply_zero (k:=k) (L:=L) (r:=r) g C h)
    (audit_left_cut_apply_add (k:=k) (L:=L) (r:=r) g C h) ?_).trans
      (audit_left_cut_face_factor (k:=k) (L:=L) .unary f g C h).symm
  intro A hm
  have e := audit_literal_slot_trace_weight (.nil z) C.pre A hm
  rw [deg_nil,zero_add] at e
  have ha : (A.pre.deg+(A.gr-1+A.tail.deg))+C.tail.deg+(r+s)+1=n := by omega
  have hs : A.pre.deg+(A.gr-1+A.tail.deg)+r+1=C.pre.deg+r+1 := by omega
  have H : auditLeftUnaryEventValue (k:=k) (L:=L) f g n (A.withRight C.tail) =
      auditUnaryLeftCupPiece (k:=k) (L:=L) f g A.pre A.arrow A.tail C.tail ha :=
    audit_left_unary_event_value (k:=k) (L:=L) f g A.pre A.arrow A.tail C.tail ha
  have J : auditLiteralSlotValue (k:=k) (L:=L) .unary f (C.pre.deg+r+1) A =
      inside f A.pre A.arrow A.tail (n:=C.pre.deg+r+1) hs := by
    unfold auditLiteralSlotValue
    rw [dif_pos hs] <;> rfl
  rw [H,J]
  exact unaryLeftPieceAtDegree (k:=k) (L:=L) f g A C.tail e h

theorem audit_right_unary_cut_column (f : TermsAt L r) (g : TermsAt L s)
    (C : AuditLiteralCut L x z) (h : C.pre.deg+C.tail.deg+(r+(s+1))=n) :
    auditRightByCut (auditRightUnaryEventValue (k:=k) (L:=L) f g n) C =
      twist r (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupInputFace .unary g) C.pre C.tail h) := by
  change ((audit_literal_slot_trace (.nil C.middle) C.tail).map
    (fun A => auditRightUnaryEventValue (k:=k) (L:=L) f g n (A.withLeft C.pre))).sum = _
  refine (audit_literal_cut_fold_transport _
    (auditLiteralSlotValue .unary g (C.tail.deg+s+1)) _
    (auditRightCutApply (k:=k) (L:=L) (s:=s) f C h)
    (audit_right_cut_apply_zero (k:=k) (L:=L) (s:=s) f C h)
    (audit_right_cut_apply_add (k:=k) (L:=L) (s:=s) f C h) ?_).trans
      (audit_right_cut_face_factor (k:=k) (L:=L) .unary f g C h).symm
  intro A hm
  have e := audit_literal_slot_trace_weight (.nil C.middle) C.tail A hm
  rw [deg_nil,zero_add] at e
  have ha : C.pre.deg+(A.pre.deg+(A.gr-1+A.tail.deg))+(r+s)+1=n := by omega
  have hs : A.pre.deg+(A.gr-1+A.tail.deg)+s+1=C.tail.deg+s+1 := by omega
  have H : auditRightUnaryEventValue (k:=k) (L:=L) f g n (A.withLeft C.pre) =
      auditUnaryRightCupPiece (k:=k) (L:=L) f g C.pre A.pre A.arrow A.tail ha :=
    audit_right_unary_event_value (k:=k) (L:=L) f g C.pre A.pre A.arrow A.tail ha
  have J : auditLiteralSlotValue (k:=k) (L:=L) .unary g (C.tail.deg+s+1) A =
      inside g A.pre A.arrow A.tail (n:=C.tail.deg+s+1) hs := by
    unfold auditLiteralSlotValue
    rw [dif_pos hs] <;> rfl
  rw [H,J]
  exact unaryRightPieceAtDegree (k:=k) (L:=L) f g C.pre A e h

#print axioms audit_left_unary_cut_column
#print axioms audit_right_unary_cut_column
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
