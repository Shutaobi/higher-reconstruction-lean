import HigherReconstruction.HRMarkedGeneralCupUnaryLeftScan
import HigherReconstruction.HRMarkedGeneralCupUnaryRightScan

/-!
# A full original unary face split at its marked arrow

The true unary face of f cup g at that arrow splits into strictly
earlier cuts, the cut immediately before that arrow, and all later
cuts. The earlier parts are the original inside g, the later parts
the original inside f. This does not yet interchange summation over
all marked arrows with summation over all cup cuts.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S} {p r s n : ℤ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 6600

private theorem splitUnaryNegativeTwistAdd {M : Type*} [AddCommGroup M] (p : ℤ) (x y : M) :
    -twist p (x+y) = -twist p x + -twist p y := by
  rw [audit_cup_twist_add]
  abel

theorem audit_general_cup_one_unary_partition (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (a : (L.hom d y).X p) (w : Walk L x d)
    (h : v.deg+(p-1+w.deg)+(r+s)+1=n) :
    inside (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s) f g) v a w h =
      auditUnaryRightCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) v a w
        (n:=n) (by rw [deg_nil,zero_add]; exact h) +
      auditUnaryRightCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v (.nil y) a w
        (n:=n) (by rw [deg_nil,zero_add]; exact h) +
      auditUnaryLeftCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v a (.nil d) w
        (n:=n) (by rw [deg_nil]; omega) := by
  let da := (L.hom d y).d p a
  let W := Walk.cons da w
  have e : (Walk.nil (L:=L) z).deg+(v.deg+W.deg)+(r+s)=n := by
    change 0+(v.deg+(Walk.cons da w).deg)+(r+s)=n
    rw [deg_cons]
    omega
  have er : v.deg+(p+1-1+w.deg)+(r+s)=n := by omega
  have e₁ : (Walk.nil (L:=L) z).deg+(v.deg+(p-1+w.deg))+(r+s)+1=n := by
    rw [deg_nil,zero_add]
    exact h
  have e₂ : v.deg+((Walk.nil (L:=L) y).deg+(p-1+w.deg))+(r+s)+1=n := by
    rw [deg_nil,zero_add]
    exact h
  have e₃ : (v.deg+(p-1+(Walk.nil (L:=L) d).deg))+w.deg+(r+s)+1=n := by
    rw [deg_nil]
    omega
  have ht : (v.append (Walk.cons da (.nil d))).deg+w.deg+(r+s)=n := by
    rw [deg_append,deg_cons,deg_nil]
    omega
  have H₁ :
      -twist (v.deg+(r+s))
        (auditCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) v W e) =
          auditUnaryRightCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) v a w e₁ := by
    have H := audit_general_cup_unary_right_scan_to (k:=k) (L:=L) (r:=r) (s:=s)
      f g (.nil z) v a w e₁
    simpa only [deg_nil,zero_add] using H
  have H₂ :
      -twist (v.deg+(r+s)) (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v W er) =
        auditUnaryRightCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v (.nil y) a w e₂ := by
    have H := audit_general_cup_unary_right_piece (k:=k) (L:=L) (r:=r) (s:=s)
      f g v (.nil y) a w e₂
    simpa only [deg_nil,add_zero,append_nil] using H
  have H₃ :
      -twist (v.deg+(r+s)) (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s)
        f g (v.append (.cons da (.nil d))) w ht) =
          auditUnaryLeftCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v a (.nil d) w e₃ :=
    audit_general_cup_unary_left_scan (k:=k) (L:=L) (r:=r) (s:=s) f g v a (.nil d) w e₃
  change -twist (v.deg+(r+s))
    (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) (v.append W)
      (by rw [deg_append]; exact e)) = _
  rw [audit_cup_scan_partition (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) v W e,
    splitUnaryNegativeTwistAdd,H₁]
  change auditUnaryRightCupScanTo (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) v a w e₁ +
    -twist (v.deg+(r+s)) (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v (.cons da w) er) = _
  rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s) f g v da w er,
    splitUnaryNegativeTwistAdd,H₂,H₃,add_assoc]

#print axioms audit_general_cup_one_unary_partition
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
