import HigherReconstruction.HRMarkedGeneralCupSharedOuter
import HigherReconstruction.HRMarkedGeneralCupFrontPiece
import HigherReconstruction.HRMarkedGeneralCupRearRead
import HigherReconstruction.HRMarkedGeneralCupOutputPiece
import HigherReconstruction.HRMarkedGeneralCupScanPrefix

/-!
# Shared outer faces cancel across the whole original cup scan

Pair the cut just before each actual arrow with the cut just after
it. At an arbitrary starting prefix the two scans sum to the first
left rear cut: the last right front cut is zero, and each adjacent
pair cancels by the verified original signed formula. At the empty
initial prefix that surviving left rear cut is also zero.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S} {p r s n : ℤ}
set_option maxHeartbeats 2800000
set_option maxRecDepth 6900

private theorem sharedOuterCupPieceAt (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) {i j : ℤ}
    (ea : v.deg+r=i) (eb : w.deg+s=j) (ec : i+j=n)
    (h : v.deg+w.deg+(r+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v w h =
      twist (s*v.deg) (L.m ec (f v ea) (g w eb)) := by
  subst i
  subst j
  rfl

private theorem sharedFrontRightNil (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (h : v.deg+0+(r+(s+1))=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1) f
      (auditCupFront (k:=k) (L:=L) (r:=s) g) v (.nil y) h = 0 := by
  have e : (v.deg+r)+(s+1)=n := by omega
  have eb : (Walk.nil (L:=L) y).deg+(s+1)=s+1 := by rw [deg_nil,zero_add]
  have H : auditCupFront (k:=k) (L:=L) (r:=s) g (.nil y) (n:=s+1) eb = 0 :=
    front_nil g (by omega)
  rw [sharedOuterCupPieceAt (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupFront g) v (.nil y) rfl eb e h,
    H,map_zero,DiagonalEnriched.twist_zero]

private theorem sharedRearLeftNil (f : TermsAt L r) (g : TermsAt L s)
    (w : Walk L x z) (h : 0+w.deg+(r+1+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s)
      (auditCupRear (k:=k) (L:=L) (r:=r) f) g (.nil z) w h = 0 := by
  have e : (r+1)+(w.deg+s)=n := by omega
  have ea : (Walk.nil (L:=L) z).deg+(r+1)=r+1 := by rw [deg_nil,zero_add]
  have H : auditCupRear (k:=k) (L:=L) (r:=r) f (.nil z) (n:=r+1) ea = 0 :=
    audit_cup_rear_empty (k:=k) (L:=L) (r:=r) f z (n:=r+1) (by omega)
  rw [sharedOuterCupPieceAt (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRear f) g (.nil z) w ea rfl e h,
    H,map_zero,LinearMap.zero_apply,DiagonalEnriched.twist_zero]

theorem audit_general_cup_adjacent_outer_cancel (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X p) (w : Walk L x d)
    (h : v.deg+(p-1+w.deg)+(r+s)+1=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRear (k:=k) (L:=L) f) g
      (v.append (.cons a (.nil d))) w (n:=n) (by
        rw [deg_append,deg_cons,deg_nil]
        omega) +
    twist r (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupFront (k:=k) (L:=L) g)
      v (.cons a w) (n:=n) (by
        rw [deg_cons]
        omega)) = 0 := by
  let V := v.append (.cons a (.nil d))
  have ev : V.deg=v.deg+(p-1) := by
    change (v.append (.cons a (.nil d))).deg=v.deg+(p-1)
    rw [deg_append,deg_cons,deg_nil,add_zero]
  have ea : V.deg+(r+1)=(v.deg+r)+p := by rw [ev]; omega
  have eb : (Walk.cons a w).deg+(s+1)=p+(w.deg+s) := by rw [deg_cons]; omega
  have el : ((v.deg+r)+p)+(w.deg+s)=n := by omega
  have er : (v.deg+r)+(p+(w.deg+s))=n := by omega
  have hl : V.deg+w.deg+(r+1+s)=n := by rw [ev]; omega
  have hr : v.deg+(Walk.cons a w).deg+(r+(s+1))=n := by rw [deg_cons]; omega
  change auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRear f) g V w hl +
    twist r (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupFront g) v (.cons a w) hr) = 0
  rw [sharedOuterCupPieceAt (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRear f) g V w ea rfl el hl,
    sharedOuterCupPieceAt (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupFront g) v (.cons a w) rfl eb er hr,
    audit_cup_rear_appended_one (k:=k) (L:=L) (r:=r) f v a ea]
  let A := L.m el (finalFace f v a (n:=(v.deg+r)+p) (by omega)) (g w rfl)
  let B := twist r (twist ((s+1)*v.deg)
    (L.m er (f v rfl) (front g (.cons a w) (n:=p+(w.deg+s)) (by rw [deg_cons]; omega))))
  change twist (s*V.deg) A+B=0
  exact (congrArg (fun t : ℤ => twist (s*t) A+B) ev).trans
    (audit_general_cup_shared_outer (k:=k) (L:=L) f g v a w h)

theorem audit_general_cup_shared_outer_scan (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) (h : v.deg+w.deg+(r+s)+1=n) :
    auditCupScan (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRear (k:=k) (L:=L) f) g v w (n:=n) (by omega) +
      twist r (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupFront (k:=k) (L:=L) g)
        v w (n:=n) (by omega)) =
    auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRear (k:=k) (L:=L) f) g v w (n:=n) (by omega) := by
  induction w with
  | nil =>
    have hL : v.deg+0+(r+1+s)=n := by change v.deg+0+(r+s)+1=n at h; omega
    have hR : v.deg+0+(r+(s+1))=n := by change v.deg+0+(r+s)+1=n at h; omega
    change auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRear f) g v (.nil x) hL +
      twist r (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupFront g) v (.nil x) hR) = _
    rw [sharedFrontRightNil (k:=k) (L:=L) f g v hR,DiagonalEnriched.twist_zero,add_zero]
  | @cons i j p₀ a w ih =>
    let V := v.append (.cons a (.nil i))
    have h' : v.deg+(p₀-1+w.deg)+(r+s)+1=n := h
    have ht : V.deg+w.deg+(r+s)+1=n := by
      change (v.append (.cons a (.nil i))).deg+w.deg+(r+s)+1=n
      rw [deg_append,deg_cons,deg_nil]
      omega
    have hl : v.deg+(Walk.cons a w).deg+(r+1+s)=n := by omega
    have hr : v.deg+(Walk.cons a w).deg+(r+(s+1))=n := by omega
    have hlt : V.deg+w.deg+(r+1+s)=n := by omega
    have hrt : V.deg+w.deg+(r+(s+1))=n := by omega
    let A := auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRear f) g v (.cons a w) hl
    let B := auditCupScan (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRear f) g V w hlt
    let C := twist r (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupFront g) v (.cons a w) hr)
    let D := twist r (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupFront g) V w hrt)
    let E := auditCupPiece (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRear f) g V w hlt
    have H : B+D=E := ih V ht
    have J : E+C=0 := audit_general_cup_adjacent_outer_cancel (k:=k) (L:=L) f g v a w h'
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRear f) g v a w hl,
      audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupFront g) v a w hr,
      audit_cup_twist_add]
    change (A+B)+(C+D)=A
    calc
      (A+B)+(C+D) = A+((B+D)+C) := by abel
      _ = A := by rw [H,J,add_zero]

theorem audit_general_walk_cup_shared_outer_cancel (f : TermsAt L r) (g : TermsAt L s)
    (w : Walk L x z) (h : w.deg+(r+s)+1=n) :
    auditWalkCup (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupRear (k:=k) (L:=L) f) g w (n:=n) (by omega) +
    twist r (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupFront (k:=k) (L:=L) g)
      w (n:=n) (by omega)) = 0 := by
  have H := audit_general_cup_shared_outer_scan (k:=k) (L:=L) f g (.nil z) w (n:=n) (by rw [deg_nil,zero_add,h])
  rw [sharedRearLeftNil (k:=k) (L:=L) f g w] at H
  exact H

#print axioms audit_general_cup_adjacent_outer_cancel
#print axioms audit_general_cup_shared_outer_scan
#print axioms audit_general_walk_cup_shared_outer_cancel
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
