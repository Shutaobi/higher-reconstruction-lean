import HigherReconstruction.HRMarkedGeneralCupOutputPiece
import HigherReconstruction.HRMarkedGeneralCupScanPrefix

/-!
# Output differential across the entire actual multi-object cup

Every cut of the original Walk uses Table.leibniz. The recursive
scan retains the exact prefix and moves one arrow at a time. The
proof adds those identities; it contains no assumption of a
single-object Frame. The input and outer Hochschild faces are not
asserted here.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S} {r s n : ℤ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

theorem audit_cup_scan_output_diff (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) (h : v.deg+w.deg+(r+s)=n) :
    (L.hom x z).d n (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v w h) =
      auditCupScan (k:=k) (L:=L) (r:=r+1) (s:=s)
        (auditCupOutputDiff (k:=k) (L:=L) (r:=r) f) g v w (n:=n+1) (by omega) +
      twist r (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s+1)
        f (auditCupOutputDiff (k:=k) (L:=L) (r:=s) g) v w (n:=n+1) (by omega)) := by
  induction w with
  | nil => exact audit_cup_piece_output_diff (k:=k) (L:=L) (r:=r) (s:=s) f g v (.nil _) h
  | @cons i j p a w ih =>
    have hl : v.deg+(p-1+w.deg)+(r+1+s)=n+1 := by
      rw [deg_cons] at h
      omega
    have hr : v.deg+(p-1+w.deg)+(r+(s+1))=n+1 := by
      rw [deg_cons] at h
      omega
    have ht : (v.append (.cons (y:=i) (z:=j) a (.nil i))).deg+w.deg+(r+s)=n := by
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s) f g v a w h,map_add,
      audit_cup_piece_output_diff (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons a w) h,
      ih (v.append (.cons (y:=i) (z:=j) a (.nil i))) ht,
      audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r+1) (s:=s) _ g v a w hl,
      audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s+1) f _ v a w hr,
      audit_cup_twist_add]
    abel

theorem audit_walk_cup_output_diff (f : TermsAt L r) (g : TermsAt L s)
    (w : Walk L x y) (h : w.deg+(r+s)=n) :
    auditCupOutputDiff (k:=k) (L:=L) (r:=r+s)
      (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s) f g) w (n:=n+1) (by omega) =
      auditWalkCup (k:=k) (L:=L) (r:=r+1) (s:=s)
        (auditCupOutputDiff (k:=k) (L:=L) (r:=r) f) g w (n:=n+1) (by omega) +
      twist r (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s+1)
        f (auditCupOutputDiff (k:=k) (L:=L) (r:=s) g) w (n:=n+1) (by omega)) := by
  rw [audit_cup_output_diff_at (k:=k) (L:=L) (r:=r+s) _ w h]
  have hw : (Walk.nil (L:=L) y).deg+w.deg+(r+s)=n := by rw [deg_nil,zero_add,h]
  exact audit_cup_scan_output_diff (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil y) w hw

#print axioms audit_cup_scan_output_diff
#print axioms audit_walk_cup_output_diff
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
