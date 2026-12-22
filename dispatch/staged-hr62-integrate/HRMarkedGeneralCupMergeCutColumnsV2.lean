import HigherReconstruction.HRMarkedGeneralCupSignedEventValues
import HigherReconstruction.HRMarkedGeneralCupCutLinear
import HigherReconstruction.HRMarkedGeneralCupSlotMember

/-!
# Both exact cut-first columns of the adjacent-merge face

The second arrow is read from the same factor of a literal cut.
When there is no such arrow the merge coefficient of that factor
is zero, exactly as in the original auditMergeFace.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d m : S} {p r s n : ℤ}
set_option maxHeartbeats 3100000
set_option maxRecDepth 7100

private theorem mergeLeftEventAtDegree (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L m d) (w : Walk L x m)
    {ell : ℤ} (e : v.deg+(p-1+u.deg)=ell) (h : ell+w.deg+(r+1+s)=n) :
    auditLeftMergeEventValue (k:=k) (L:=L) f g n ⟨d,y,m,p,v,a,u,w⟩ =
      twist (s*ell) (L.m (show (ell+r+1)+(w.deg+s)=n by omega)
        (auditMergeFace (k:=k) (L:=L) f v a u (n:=ell+r+1) (by omega)) (g w rfl)) := by
  subst ell
  cases u with
  | nil =>
    have hv : (v.deg+(p-1+0))+w.deg+(r+1+s)=n := h
    have hm : (v.deg+(p-1+0)+r+1)+(w.deg+s)=n := by omega
    rw [audit_left_merge_event_empty (k:=k) (L:=L) f g v a w]
    change (0 : (L.hom x z).X n) =
      twist (s*(v.deg+(p-1+0))) (L.m hm 0 (g w rfl))
    rw [map_zero,LinearMap.zero_apply,DiagonalEnriched.twist_zero]
  | @cons i j q b u =>
    have h' : (v.deg+(p-1+(q-1+u.deg)))+w.deg+(r+s)+1=n := by
      change (v.deg+(p-1+(q-1+u.deg)))+w.deg+(r+1+s)=n at h
      omega
    exact audit_left_merge_event_value (k:=k) (L:=L) f g v a b u w h'

private theorem mergeRightEventAtDegree (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L m z) (u : Walk L y m) (a : (L.hom d y).X p) (w : Walk L x d)
    {ell : ℤ} (e : u.deg+(p-1+w.deg)=ell) (h : v.deg+ell+(r+(s+1))=n) :
    auditRightMergeEventValue (k:=k) (L:=L) f g n ⟨m,d,y,p,v,u,a,w⟩ =
      twist r (twist ((s+1)*v.deg) (L.m (show (v.deg+r)+(ell+s+1)=n by omega)
        (f v rfl) (auditMergeFace (k:=k) (L:=L) g u a w (n:=ell+s+1) (by omega)))) := by
  subst ell
  cases w with
  | nil =>
    have hz : auditMergeFace (k:=k) (L:=L) g u a (.nil x)
        (n:=u.deg+(p-1+0)+s+1) rfl = 0 := rfl
    rw [audit_right_merge_event_empty (k:=k) (L:=L) f g v u a, hz,
      map_zero,DiagonalEnriched.twist_zero,DiagonalEnriched.twist_zero]
  | @cons i j q b w =>
    have h' : v.deg+(u.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n := by
      change v.deg+(u.deg+(p-1+(q-1+w.deg)))+(r+(s+1))=n at h
      omega
    exact audit_right_merge_event_value (k:=k) (L:=L) f g v u a b w h'

theorem audit_left_merge_cut_column (f : TermsAt L r) (g : TermsAt L s)
    (C : AuditLiteralCut L x z) (h : C.pre.deg+C.tail.deg+(r+1+s)=n) :
    auditLeftByCut (auditLeftMergeEventValue (k:=k) (L:=L) f g n) C =
      auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupInputFace .merge f) g C.pre C.tail h := by
  change ((audit_literal_slot_trace (.nil z) C.pre).map
    (fun A => auditLeftMergeEventValue (k:=k) (L:=L) f g n (A.withRight C.tail))).sum = _
  refine (audit_literal_cut_fold_transport _
    (auditLiteralSlotValue .merge f (C.pre.deg+r+1)) _
    (auditLeftCutApply (k:=k) (L:=L) (r:=r) g C h)
    (audit_left_cut_apply_zero (k:=k) (L:=L) (r:=r) g C h)
    (audit_left_cut_apply_add (k:=k) (L:=L) (r:=r) g C h) ?_).trans
      (audit_left_cut_face_factor (k:=k) (L:=L) .merge f g C h).symm
  intro A hm
  have e := audit_literal_slot_trace_weight (.nil z) C.pre A hm
  rw [deg_nil,zero_add] at e
  have hs : A.pre.deg+(A.gr-1+A.tail.deg)+r+1=C.pre.deg+r+1 := by omega
  have J : auditLiteralSlotValue (k:=k) (L:=L) .merge f (C.pre.deg+r+1) A =
      auditMergeFace (k:=k) (L:=L) f A.pre A.arrow A.tail (n:=C.pre.deg+r+1) hs := by
    unfold auditLiteralSlotValue
    rw [dif_pos hs]
    rfl
  rw [J]
  exact mergeLeftEventAtDegree (k:=k) (L:=L) f g A.pre A.arrow A.tail C.tail e h

theorem audit_right_merge_cut_column (f : TermsAt L r) (g : TermsAt L s)
    (C : AuditLiteralCut L x z) (h : C.pre.deg+C.tail.deg+(r+(s+1))=n) :
    auditRightByCut (auditRightMergeEventValue (k:=k) (L:=L) f g n) C =
      twist r (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupInputFace .merge g) C.pre C.tail h) := by
  change ((audit_literal_slot_trace (.nil C.middle) C.tail).map
    (fun A => auditRightMergeEventValue (k:=k) (L:=L) f g n (A.withLeft C.pre))).sum = _
  refine (audit_literal_cut_fold_transport _
    (auditLiteralSlotValue .merge g (C.tail.deg+s+1)) _
    (auditRightCutApply (k:=k) (L:=L) (s:=s) f C h)
    (audit_right_cut_apply_zero (k:=k) (L:=L) (s:=s) f C h)
    (audit_right_cut_apply_add (k:=k) (L:=L) (s:=s) f C h) ?_).trans
      (audit_right_cut_face_factor (k:=k) (L:=L) .merge f g C h).symm
  intro A hm
  have e := audit_literal_slot_trace_weight (.nil C.middle) C.tail A hm
  rw [deg_nil,zero_add] at e
  have hs : A.pre.deg+(A.gr-1+A.tail.deg)+s+1=C.tail.deg+s+1 := by omega
  have J : auditLiteralSlotValue (k:=k) (L:=L) .merge g (C.tail.deg+s+1) A =
      auditMergeFace (k:=k) (L:=L) g A.pre A.arrow A.tail (n:=C.tail.deg+s+1) hs := by
    unfold auditLiteralSlotValue
    rw [dif_pos hs]
    rfl
  rw [J]
  exact mergeRightEventAtDegree (k:=k) (L:=L) f g C.pre A.pre A.arrow A.tail e h

#print axioms audit_left_merge_cut_column
#print axioms audit_right_merge_cut_column
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
