import HigherReconstruction.HRMarkedGeneralCupSignedEventValues

/-!
# The exact later-cut row of one original unary event

Summing the event evaluation over the original cut list of the
remaining walk gives the already proved unary-left scan, with that
very marked arrow and original prefix. This is the mark-first side
of the left finite sum interchange.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d m : S} {p r s n : ℤ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 6600

theorem audit_unary_left_scan_eq_event_row (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L m d) (w : Walk L x m)
    (h : (v.deg+(p-1+u.deg))+w.deg+(r+s)+1=n) :
    auditUnaryLeftCupScan (k:=k) (L:=L) f g v a u w h =
      ((audit_literal_cut_trace u w).map (fun C =>
        auditLeftUnaryEventValue (k:=k) (L:=L) f g n
          ⟨d,y,C.middle,p,v,a,C.pre,C.tail⟩)).sum := by
  induction w with
  | nil =>
    change auditUnaryLeftCupPiece (k:=k) (L:=L) f g v a u (.nil _) h =
      auditLeftUnaryEventValue (k:=k) (L:=L) f g n ⟨d,y,_,p,v,a,u,.nil _⟩+0
    rw [audit_left_unary_event_value (k:=k) (L:=L) f g v a u (.nil _) h,add_zero]
  | @cons i j j₀ b w ih =>
    let U := u.append (.cons (y:=i) (z:=j) b (.nil i))
    have ht : (v.deg+(p-1+U.deg))+w.deg+(r+s)+1=n := by
      change (v.deg+(p-1+(u.append (.cons b (.nil i))).deg))+w.deg+(r+s)+1=n
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    change auditUnaryLeftCupPiece (k:=k) (L:=L) f g v a u (.cons b w) h +
      auditUnaryLeftCupScan (k:=k) (L:=L) f g v a U w ht =
        auditLeftUnaryEventValue (k:=k) (L:=L) f g n ⟨d,y,j,p,v,a,u,.cons b w⟩ +
          ((audit_literal_cut_trace U w).map (fun C =>
            auditLeftUnaryEventValue (k:=k) (L:=L) f g n ⟨d,y,C.middle,p,v,a,C.pre,C.tail⟩)).sum
    rw [audit_left_unary_event_value (k:=k) (L:=L) f g v a u (.cons b w) h,ih U ht]

#print axioms audit_unary_left_scan_eq_event_row
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
