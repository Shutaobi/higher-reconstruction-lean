import HigherReconstruction.HRMarkedGeneralCupRearPiece
import HigherReconstruction.HRMarkedGeneralCupRearRead

/-!
# Each actual cup cut with the final arrow in its second factor

Read the rear cochain by the exact finalFace on the actual
right suffix ending in that arrow. The nonempty-cut equality
then follows from Table associativity; the terminal cut with an
empty right suffix gives zero.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z d : S} {p r s n : ℤ}
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200

private theorem rearCutValueAt (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) {i j : ℤ}
    (ea : v.deg+r=i) (eb : w.deg+s=j) (ec : i+j=n)
    (h : v.deg+w.deg+(r+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v w h =
      twist (s*v.deg) (L.m ec (f v ea) (g w eb)) := by
  subst i
  subst j
  rfl

theorem audit_general_cup_rear_cut_appended (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (u : Walk L d y) (a : (L.hom x d).X p)
    (h : v.deg+(u.append (.cons a (.nil x))).deg+(r+(s+1))=n) :
    twist r (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1) f
      (auditCupRear (k:=k) (L:=L) (r:=s) g) v (u.append (.cons a (.nil x))) h) =
        -twist (v.deg+u.deg+(r+s))
          (L.m (show (v.deg+u.deg+(r+s))+p=n by
              rw [deg_append,deg_cons,deg_nil] at h; omega)
            (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v u rfl) a) := by
  have eg : (u.append (.cons a (.nil x))).deg+(s+1)=(u.deg+s)+p := by
    rw [deg_append,deg_cons,deg_nil]
    omega
  have e : (v.deg+r)+((u.deg+s)+p)=n := by
    rw [deg_append,deg_cons,deg_nil] at h
    omega
  have h' : (v.deg+u.deg)+(p-1)+(r+s)+1=n := by
    rw [deg_append,deg_cons,deg_nil] at h
    omega
  rw [rearCutValueAt (k:=k) (L:=L) (r:=r) (s:=s+1) f
    (auditCupRear (k:=k) (L:=L) (r:=s) g) v (u.append (.cons a (.nil x))) rfl eg e h,
    audit_cup_rear_appended_one (k:=k) (L:=L) (r:=s) g u a eg]
  exact (audit_general_cup_rear_piece (k:=k) (L:=L) (r:=r) (s:=s) f g v u a h').symm

theorem audit_general_cup_rear_empty_cut (f : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (h : v.deg+0+(r+(s+1))=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1)
      f (auditCupRear (k:=k) (L:=L) (r:=s) g) v (.nil y) h = 0 := by
  have e : (v.deg+r)+(s+1)=n := by omega
  have en : (Walk.nil (L:=L) y).deg+(s+1)=s+1 := by rw [deg_nil,zero_add]
  have hz : auditCupRear (k:=k) (L:=L) (r:=s) g (.nil y) (n:=s+1) en = 0 :=
    audit_cup_rear_empty (k:=k) (L:=L) (r:=s) g y (n:=s+1) (by omega)
  rw [rearCutValueAt (k:=k) (L:=L) (r:=r) (s:=s+1) f
    (auditCupRear (k:=k) (L:=L) (r:=s) g) v (.nil y) rfl en e h,
    hz,map_zero,DiagonalEnriched.twist_zero]

#print axioms audit_general_cup_rear_cut_appended
#print axioms audit_general_cup_rear_empty_cut
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
