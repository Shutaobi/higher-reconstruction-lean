import HigherReconstruction.HRMarkedGeneralCupMergeLeftScan
import HigherReconstruction.HRMarkedGeneralCupMergeRightScan

/-!
# The full original binary merge face split at that adjacent pair

The genuine collapse in the cup cochain is split into the same
strict-before cut scan, the immediate-before cut, and cuts after
the merged arrow. There is no cut between the two original arrows.
This does not yet interchange the sum over all pairs and cuts.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d o : S} {p q r s n : ℤ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 6600

theorem audit_general_cup_one_merge_partition (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X p) (b₀ : (L.hom o d).X q) (w : Walk L x o)
    (h : v.deg+(p-1+(q-1+w.deg))+(r+s)+1=n) :
    collapse (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s) f g) v a b₀ w h =
      auditMergeRightCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) v a b₀ w
        (n:=n) (by rw [deg_nil,zero_add]; exact h) +
      auditMergeRightCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v (.nil y) a b₀ w
        (n:=n) (by rw [deg_nil,zero_add]; exact h) +
      auditMergeLeftCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v a b₀ (.nil o) w
        (n:=n) (by rw [deg_nil]; omega) := by
  let da := L.m (rfl : p+q=p+q) a b₀
  let W := Walk.cons da w
  have e : (Walk.nil (L:=L) z).deg+(v.deg+W.deg)+(r+s)=n := by
    change 0+(v.deg+(Walk.cons da w).deg)+(r+s)=n
    rw [deg_cons]
    omega
  have er : v.deg+(p+q-1+w.deg)+(r+s)=n := by omega
  have e₁ : (Walk.nil (L:=L) z).deg+(v.deg+(p-1+(q-1+w.deg)))+(r+s)+1=n := by
    rw [deg_nil,zero_add]
    exact h
  have e₂ : v.deg+((Walk.nil (L:=L) y).deg+(p-1+(q-1+w.deg)))+(r+s)+1=n := by
    rw [deg_nil,zero_add]
    exact h
  have e₃ : (v.deg+(p-1+(q-1+(Walk.nil (L:=L) o).deg)))+w.deg+(r+s)+1=n := by
    rw [deg_nil]
    omega
  have ht : (v.append (Walk.cons da (.nil d))).deg+w.deg+(r+s)=n := by
    rw [deg_append,deg_cons,deg_nil]
    omega
  have H₁ :
      twist (v.deg+(r+s)+(p-1))
        (auditCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) v W e) =
          auditMergeRightCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) v a b₀ w e₁ := by
    have H := audit_general_cup_merge_right_scan_to (k:=k) (L:=L) (r:=r) (s:=s)
      f g (.nil z) v a b₀ w e₁
    simpa only [deg_nil,zero_add] using H
  have H₂ :
      twist (v.deg+(r+s)+(p-1)) (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v W er) =
        auditMergeRightCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v (.nil y) a b₀ w e₂ := by
    have H := audit_general_cup_merge_right_piece (k:=k) (L:=L) (r:=r) (s:=s)
      f g v (.nil y) a b₀ w e₂
    simpa only [deg_nil,add_zero,append_nil] using H
  have H₃ :
      twist (v.deg+(r+s)+(p-1)) (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s)
        f g (v.append (.cons da (.nil o))) w ht) =
          auditMergeLeftCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v a b₀ (.nil o) w e₃ :=
    audit_general_cup_merge_left_scan (k:=k) (L:=L) (r:=r) (s:=s) f g v a b₀ (.nil o) w e₃
  change twist (v.deg+(r+s)+(p-1))
    (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) (v.append W)
      (by rw [deg_append]; exact e)) = _
  rw [audit_cup_scan_partition (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) v W e,
    audit_cup_twist_add,H₁]
  change auditMergeRightCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) v a b₀ w e₁ +
    twist (v.deg+(r+s)+(p-1)) (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons da w) er) = _
  rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s) f g v da w er,
    audit_cup_twist_add,H₂,H₃,add_assoc]

#print axioms audit_general_cup_one_merge_partition
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
