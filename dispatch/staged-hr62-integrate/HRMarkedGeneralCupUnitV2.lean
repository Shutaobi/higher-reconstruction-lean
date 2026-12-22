import HigherReconstruction.HRMarkedWalkUnitTransport
import HigherReconstruction.HRMarkedGeneralCupScanPrefix

/-!
# The actual canonical unit for the original Walk cup, all degrees

Only the first cut survives for a unit in the left factor, and only
the final cut for a unit in the right factor. These are strict
pointwise identities on the original multi-object cochains, with
no closedness assumption or identification of an external model.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S} {p r n : ℤ}
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

private theorem originalUnitTwistZero {G : Type*} [AddCommGroup G] (a : G) : twist 0 a=a := by
  simp [twist]

private theorem originalUnitCupPieceAt {r s : ℤ} (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) {i j : ℤ}
    (ea : v.deg+r=i) (eb : w.deg+s=j) (ec : i+j=n)
    (h : v.deg+w.deg+(r+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v w h =
      twist (s*v.deg) (L.m ec (f v ea) (g w eb)) := by
  subst i
  subst j
  rfl

private theorem originalUnitAppendRightNil (v : Walk L y z) : v.append (.nil y)=v := by
  induction v with
  | nil => rfl
  | cons a w ih => rw [append_cons,ih]

private theorem originalUnitTermsCongr (f : TermsAt L r) {v w : Walk L x z}
    {ev : v.deg+r=n} {ew : w.deg+r=n} (h : v=w) : f v ev=f w ew := by
  subst w
  rfl

private theorem originalUnitLeftEmptyPiece (f : TermsAt L r) (w : Walk L x z)
    (h : 0+w.deg+(0+r)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=0) (s:=r) (auditUnitCycle L).terms f (.nil z) w h =
      f w (n:=n) (by omega) := by
  have e : w.deg+r=n := by omega
  have ef : (Walk.nil (L:=L) z).deg+0=0 := rfl
  rw [originalUnitCupPieceAt (k:=k) (L:=L) (r:=0) (s:=r) (auditUnitCycle L).terms f
    (.nil z) w ef e (zero_add n) h]
  change twist (r*0) (L.m (zero_add n) (L.id z) (f w e))=f w e
  rw [mul_zero,originalUnitTwistZero,(L.unit (f w e)).1]

private theorem originalUnitRightEmptyPiece (f : TermsAt L r) (v : Walk L x z)
    (h : v.deg+0+(r+0)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=0) f (auditUnitCycle L).terms v (.nil x) h =
      f v (n:=n) (by omega) := by
  have e : v.deg+r=n := by omega
  have ef : (Walk.nil (L:=L) x).deg+0=0 := rfl
  rw [originalUnitCupPieceAt (k:=k) (L:=L) (r:=r) (s:=0) f (auditUnitCycle L).terms
    v (.nil x) e ef (add_zero n) h]
  change twist (0*v.deg) (L.m (add_zero n) (f v e) (L.id x))=f v e
  rw [zero_mul,originalUnitTwistZero,(L.unit (f v e)).2]

private theorem originalUnitLeftNonemptyPiece (f : TermsAt L r)
    (a : (L.hom d z).X p) (v : Walk L y d) (w : Walk L x y)
    (h : (Walk.cons a v).deg+w.deg+(0+r)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=0) (s:=r) (auditUnitCycle L).terms f (.cons a v) w h=0 := by
  have ef : ((Walk.cons a v).deg+0)+(w.deg+r)=n := by omega
  have hz : (auditUnitCycle L).terms (.cons a v) (n:=(Walk.cons a v).deg+0) rfl = 0 := rfl
  rw [originalUnitCupPieceAt (k:=k) (L:=L) (r:=0) (s:=r) (auditUnitCycle L).terms f
    (.cons a v) w rfl rfl ef h,hz,map_zero,LinearMap.zero_apply,DiagonalEnriched.twist_zero]

private theorem originalUnitRightNonemptyPiece (f : TermsAt L r)
    (v : Walk L y z) (a : (L.hom d y).X p) (w : Walk L x d)
    (h : v.deg+(Walk.cons a w).deg+(r+0)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=0) f (auditUnitCycle L).terms v (.cons a w) h=0 := by
  have ef : (v.deg+r)+((Walk.cons a w).deg+0)=n := by omega
  have hz : (auditUnitCycle L).terms (.cons a w) (n:=(Walk.cons a w).deg+0) rfl = 0 := rfl
  rw [originalUnitCupPieceAt (k:=k) (L:=L) (r:=r) (s:=0) f (auditUnitCycle L).terms
    v (.cons a w) rfl rfl ef h,hz,map_zero,DiagonalEnriched.twist_zero]

private theorem originalUnitLeftNonemptyScan (f : TermsAt L r)
    (a : (L.hom d z).X p) (v : Walk L y d) (w : Walk L x y)
    (h : (Walk.cons a v).deg+w.deg+(0+r)=n) :
    auditCupScan (k:=k) (L:=L) (r:=0) (s:=r) (auditUnitCycle L).terms f (.cons a v) w h=0 := by
  induction w with
  | nil => exact originalUnitLeftNonemptyPiece (k:=k) (L:=L) f a v (.nil _) h
  | @cons i j q b w ih =>
    let V := v.append (.cons b (.nil i))
    have hv : (Walk.cons a V).deg+w.deg+(0+r)=n := by
      change (Walk.cons a (v.append (.cons b (.nil i)))).deg+w.deg+(0+r)=n
      rw [deg_cons,deg_append,deg_cons,deg_nil]
      rw [deg_cons,deg_cons] at h
      omega
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=0) (s:=r) (auditUnitCycle L).terms f (.cons a v) b w h,
      originalUnitLeftNonemptyPiece (k:=k) (L:=L) f a v (.cons b w) h]
    change 0+auditCupScan (k:=k) (L:=L) (r:=0) (s:=r) (auditUnitCycle L).terms f (.cons a V) w hv=0
    rw [ih V hv,add_zero]

private theorem originalUnitRightScan (f : TermsAt L r)
    (v : Walk L y z) (w : Walk L x y) (h : v.deg+w.deg+(r+0)=n) :
    auditCupScan (k:=k) (L:=L) (r:=r) (s:=0) f (auditUnitCycle L).terms v w h =
      f (v.append w) (n:=n) (by rw [deg_append]; omega) := by
  induction w with
  | nil =>
    change auditCupPiece (k:=k) (L:=L) (r:=r) (s:=0) f (auditUnitCycle L).terms v (.nil x) h = _
    rw [originalUnitRightEmptyPiece (k:=k) (L:=L) f v h]
    exact originalUnitTermsCongr (k:=k) (L:=L) f (originalUnitAppendRightNil v).symm
  | @cons i j q a w ih =>
    let U := Walk.cons (y:=i) (z:=j) a (.nil i)
    let V := v.append U
    have ht : V.deg+w.deg+(r+0)=n := by
      change (v.append (.cons a (.nil i))).deg+w.deg+(r+0)=n
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=0) f (auditUnitCycle L).terms v a w h,
      originalUnitRightNonemptyPiece (k:=k) (L:=L) f v a w h,zero_add, ih V ht]
    exact originalUnitTermsCongr (k:=k) (L:=L) f (audit_cup_slot_append_assoc v U w)

theorem audit_original_walk_cup_left_unit (f : TermsAt L r)
    (w : Walk L x z) (h : w.deg+r=n) :
    auditWalkCup (k:=k) (L:=L) (r:=0) (s:=r) (auditUnitCycle L).terms f w (n:=n) (by omega)=f w h := by
  have H : (Walk.nil (L:=L) z).deg+w.deg+(0+r)=n := by rw [deg_nil,zero_add,zero_add,h]
  change auditCupScan (k:=k) (L:=L) (r:=0) (s:=r) (auditUnitCycle L).terms f (.nil z) w H = _
  cases w with
  | nil => exact originalUnitLeftEmptyPiece (k:=k) (L:=L) f (.nil _) H
  | @cons i j q a w =>
    have ht : (Walk.cons a (.nil i)).deg+w.deg+(0+r)=n := by
      rw [deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=0) (s:=r) (auditUnitCycle L).terms f (.nil _) a w H,
      originalUnitLeftEmptyPiece (k:=k) (L:=L) f (.cons a w) H]
    change f (.cons a w) h + auditCupScan (k:=k) (L:=L) (r:=0) (s:=r)
      (auditUnitCycle L).terms f (.cons a (.nil i)) w ht = f (.cons a w) h
    rw [originalUnitLeftNonemptyScan (k:=k) (L:=L) f a (.nil i) w ht,add_zero]

theorem audit_original_walk_cup_right_unit (f : TermsAt L r)
    (w : Walk L x z) (h : w.deg+r=n) :
    auditWalkCup (k:=k) (L:=L) (r:=r) (s:=0) f (auditUnitCycle L).terms w (n:=n) (by omega)=f w h := by
  have H : (Walk.nil (L:=L) z).deg+w.deg+(r+0)=n := by rw [deg_nil,zero_add,add_zero,h]
  exact originalUnitRightScan (k:=k) (L:=L) f (.nil z) w H

#print axioms audit_original_walk_cup_left_unit
#print axioms audit_original_walk_cup_right_unit
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
