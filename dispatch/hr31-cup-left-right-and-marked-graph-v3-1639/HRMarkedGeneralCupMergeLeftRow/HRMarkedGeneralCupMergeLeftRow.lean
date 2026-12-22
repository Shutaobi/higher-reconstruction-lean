import HigherReconstruction.HRMarkedGeneralCupSignedEventValues
import HigherReconstruction.HRMarkedGeneralCupCutTraceFixedPrefix

/-!
# The exact later-cut row of one original adjacent-merge event

The cut immediately before the second arrow is not a left merge:
its event is exactly zero. Adding that second original arrow to
every later prefix gives precisely the actual left merge scan.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d m o : S} {p q r s n : ℤ}
set_option maxHeartbeats 2650000
set_option maxRecDepth 6900

theorem audit_merge_left_scan_eq_event_row (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X p) (b₀ : (L.hom o d).X q)
    (u : Walk L m o) (w : Walk L x m)
    (h : (v.deg+(p-1+(q-1+u.deg)))+w.deg+(r+s)+1=n) :
    auditMergeLeftCupScan (k:=k) (L:=L) f g v a b₀ u w h =
      ((audit_literal_cut_trace u w).map (fun C =>
        auditLeftMergeEventValue (k:=k) (L:=L) f g n
          ⟨d,y,C.middle,p,v,a,.cons b₀ C.pre,C.tail⟩)).sum := by
  induction w with
  | nil =>
    change auditMergeLeftCupPiece (k:=k) (L:=L) f g v a b₀ u (.nil _) h =
      auditLeftMergeEventValue (k:=k) (L:=L) f g n ⟨d,y,_,p,v,a,.cons b₀ u,.nil _⟩+0
    rw [audit_left_merge_event_value (k:=k) (L:=L) f g v a b₀ u (.nil _) h,add_zero]
  | @cons i j p₀ b w ih =>
    let U := u.append (.cons (y:=i) (z:=j) b (.nil i))
    have ht : (v.deg+(p-1+(q-1+U.deg)))+w.deg+(r+s)+1=n := by
      change (v.deg+(p-1+(q-1+(u.append (.cons b (.nil i))).deg)))+w.deg+(r+s)+1=n
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    change auditMergeLeftCupPiece (k:=k) (L:=L) f g v a b₀ u (.cons b w) h +
      auditMergeLeftCupScan (k:=k) (L:=L) f g v a b₀ U w ht =
        auditLeftMergeEventValue (k:=k) (L:=L) f g n ⟨d,y,j,p,v,a,.cons b₀ u,.cons b w⟩ +
          ((audit_literal_cut_trace U w).map (fun C =>
            auditLeftMergeEventValue (k:=k) (L:=L) f g n
              ⟨d,y,C.middle,p,v,a,.cons b₀ C.pre,C.tail⟩)).sum
    rw [audit_left_merge_event_value (k:=k) (L:=L) f g v a b₀ u (.cons b w) h,ih U ht]

theorem audit_merge_left_row_empty_tail (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom x y).X p) :
    auditLeftByNewSlot (auditLeftMergeEventValue (k:=k) (L:=L) f g n)
      (⟨x,y,p,v,a,.nil x⟩ : AuditLiteralSlot L x z) = 0 := by
  change auditLeftMergeEventValue (k:=k) (L:=L) f g n
    ⟨x,y,x,p,v,a,.nil x,.nil x⟩ + 0 = 0
  rw [audit_left_merge_event_empty (k:=k) (L:=L) f g v a (.nil x),add_zero]

theorem audit_merge_left_row_cons_tail (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X p) (b₀ : (L.hom o d).X q) (w : Walk L x o)
    (h : (v.deg+(p-1+(q-1+0)))+w.deg+(r+s)+1=n) :
    auditLeftByNewSlot (auditLeftMergeEventValue (k:=k) (L:=L) f g n)
      (⟨d,y,p,v,a,.cons b₀ w⟩ : AuditLiteralSlot L x z) =
    auditMergeLeftCupScan (k:=k) (L:=L) f g v a b₀ (.nil o) w h := by
  let B := Walk.cons b₀ (.nil o)
  have T : audit_literal_cut_trace B w =
      (audit_literal_cut_trace (.nil o) w).map (fun C => C.withFixedPrefix B) := by
    simpa only [B,append_cons,append_nil] using
      (audit_literal_cut_trace_fixed_prefix (k:=k) (L:=L) B (.nil o) w)
  change auditLeftMergeEventValue (k:=k) (L:=L) f g n ⟨d,y,d,p,v,a,.nil d,.cons b₀ w⟩ +
      ((audit_literal_cut_trace B w).map (fun C =>
        auditLeftMergeEventValue (k:=k) (L:=L) f g n ⟨d,y,C.middle,p,v,a,C.pre,C.tail⟩)).sum = _
  rw [audit_left_merge_event_empty (k:=k) (L:=L) f g v a (.cons b₀ w),zero_add,T,List.map_map]
  exact (audit_merge_left_scan_eq_event_row (k:=k) (L:=L) f g v a b₀ (.nil o) w h).symm

#print axioms audit_merge_left_scan_eq_event_row
#print axioms audit_merge_left_row_empty_tail
#print axioms audit_merge_left_row_cons_tail
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
