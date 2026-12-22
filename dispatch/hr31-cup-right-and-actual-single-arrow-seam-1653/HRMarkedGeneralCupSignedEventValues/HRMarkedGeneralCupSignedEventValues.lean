import HigherReconstruction.HRMarkedGeneralCupLeftInterchange
import HigherReconstruction.HRMarkedGeneralCupRightInterchange
import HigherReconstruction.HRMarkedGeneralCupUnaryLeftScan
import HigherReconstruction.HRMarkedGeneralCupUnaryRightScan
import HigherReconstruction.HRMarkedGeneralCupMergeLeftScan
import HigherReconstruction.HRMarkedGeneralCupMergeRightScan

/-!
# The original signed coefficients on the same typed cut/slot events

Unary evaluation reads the original inside term. For the binary
version read the actual next arrow in the same factor before applying
collapse. An empty remaining suffix has exactly zero merge value:
this removes the cut separating the original adjacent pair without
inventing a second set of events.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d m o : S} {p q r s n : ℤ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 6600

def auditLeftUnaryEventValue (f : TermsAt L r) (g : TermsAt L s)
    (n : ℤ) (C : AuditLeftCupEvent L x z) : (L.hom x z).X n :=
  if h : (C.before.deg+(C.gr-1+C.leftTail.deg))+C.right.deg+(r+s)+1=n then
    auditUnaryLeftCupPiece (k:=k) (L:=L) f g C.before C.marked C.leftTail C.right h
  else 0

def auditRightUnaryEventValue (f : TermsAt L r) (g : TermsAt L s)
    (n : ℤ) (C : AuditRightCupEvent L x z) : (L.hom x z).X n :=
  if h : C.left.deg+(C.rightPrefix.deg+(C.gr-1+C.rightTail.deg))+(r+s)+1=n then
    auditUnaryRightCupPiece (k:=k) (L:=L) f g C.left C.rightPrefix C.marked C.rightTail h
  else 0

def auditLeftMergeEventValue (f : TermsAt L r) (g : TermsAt L s)
    (n : ℤ) (C : AuditLeftCupEvent L x z) : (L.hom x z).X n :=
  Walk.rec (motive:=fun y _ => (L.hom y C.afterObj).X C.gr → (L.hom x z).X n)
    (fun _ => 0)
    (fun {_ _ q} b u _ a =>
      if h : (C.before.deg+(C.gr-1+(q-1+u.deg)))+C.right.deg+(r+s)+1=n then
        auditMergeLeftCupPiece (k:=k) (L:=L) f g C.before a b u C.right h
      else 0) C.leftTail C.marked

def auditRightMergeEventValue (f : TermsAt L r) (g : TermsAt L s)
    (n : ℤ) (C : AuditRightCupEvent L x z) : (L.hom x z).X n :=
  Walk.rec (motive:=fun y _ => (L.hom y C.afterObj).X C.gr → (L.hom x z).X n)
    (fun _ => 0)
    (fun {_ _ q} b w _ a =>
      if h : C.left.deg+(C.rightPrefix.deg+(C.gr-1+(q-1+w.deg)))+(r+s)+1=n then
        auditMergeRightCupPiece (k:=k) (L:=L) f g C.left C.rightPrefix a b w h
      else 0) C.rightTail C.marked

theorem audit_left_unary_event_value (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L m d) (w : Walk L x m)
    (h : (v.deg+(p-1+u.deg))+w.deg+(r+s)+1=n) :
    auditLeftUnaryEventValue (k:=k) (L:=L) f g n ⟨d,y,m,p,v,a,u,w⟩ =
      auditUnaryLeftCupPiece (k:=k) (L:=L) f g v a u w h := by
  unfold auditLeftUnaryEventValue
  rw [dif_pos h]

theorem audit_right_unary_event_value (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L m z) (u : Walk L y m) (a : (L.hom d y).X p) (w : Walk L x d)
    (h : v.deg+(u.deg+(p-1+w.deg))+(r+s)+1=n) :
    auditRightUnaryEventValue (k:=k) (L:=L) f g n ⟨m,d,y,p,v,u,a,w⟩ =
      auditUnaryRightCupPiece (k:=k) (L:=L) f g v u a w h := by
  unfold auditRightUnaryEventValue
  rw [dif_pos h]

theorem audit_left_merge_event_value (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X p) (b : (L.hom o d).X q)
    (u : Walk L m o) (w : Walk L x m)
    (h : (v.deg+(p-1+(q-1+u.deg)))+w.deg+(r+s)+1=n) :
    auditLeftMergeEventValue (k:=k) (L:=L) f g n ⟨d,y,m,p,v,a,.cons b u,w⟩ =
      auditMergeLeftCupPiece (k:=k) (L:=L) f g v a b u w h := by
  change (if h' : (v.deg+(p-1+(q-1+u.deg)))+w.deg+(r+s)+1=n then
    auditMergeLeftCupPiece (k:=k) (L:=L) f g v a b u w h' else 0) = _
  rw [dif_pos h]

theorem audit_right_merge_event_value (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L m z) (u : Walk L y m) (a : (L.hom d y).X p)
    (b : (L.hom o d).X q) (w : Walk L x o)
    (h : v.deg+(u.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n) :
    auditRightMergeEventValue (k:=k) (L:=L) f g n ⟨m,d,y,p,v,u,a,.cons b w⟩ =
      auditMergeRightCupPiece (k:=k) (L:=L) f g v u a b w h := by
  change (if h' : v.deg+(u.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n then
    auditMergeRightCupPiece (k:=k) (L:=L) f g v u a b w h' else 0) = _
  rw [dif_pos h]

theorem audit_left_merge_event_empty (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X p) (w : Walk L x d) :
    auditLeftMergeEventValue (k:=k) (L:=L) f g n ⟨d,y,d,p,v,a,.nil d,w⟩ = 0 := rfl

theorem audit_right_merge_event_empty (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L m z) (u : Walk L y m) (a : (L.hom x y).X p) :
    auditRightMergeEventValue (k:=k) (L:=L) f g n ⟨m,x,y,p,v,u,a,.nil x⟩ = 0 := rfl

#print axioms audit_left_unary_event_value
#print axioms audit_right_unary_event_value
#print axioms audit_left_merge_event_value
#print axioms audit_right_merge_event_value
#print axioms audit_left_merge_event_empty
#print axioms audit_right_merge_event_empty
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
