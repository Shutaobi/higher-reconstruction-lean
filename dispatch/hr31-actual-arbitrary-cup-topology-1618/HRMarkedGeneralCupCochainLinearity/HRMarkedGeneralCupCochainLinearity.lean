import HigherReconstruction.HRMarkedGeneralCupOutputPiece
import HigherReconstruction.HRMarkedGeneralCupScanPrefix

/-!
# Additivity in both cochain variables of the same original cup

This is different from multilinearity in the arrow slots. It is
used to join the independently checked differential components.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S} {r s n : ℤ}
set_option maxHeartbeats 2600000
set_option maxRecDepth 6900

inductive AuditCupCochainOp
  | plus
  | minus

def AuditCupCochainOp.eval {G : Type*} [AddCommGroup G] (op : AuditCupCochainOp) (a b : G) : G :=
  match op with
  | .plus => a+b
  | .minus => a-b

def auditCupCochainCombine (op : AuditCupCochainOp) (f g : TermsAt L r) : TermsAt L r :=
  fun {_ _ _} w h => op.eval (f w h) (g w h)

theorem audit_cup_twist_combine {G : Type*} [AddCommGroup G] (op : AuditCupCochainOp)
    (p : ℤ) (a b : G) :
    twist p (op.eval a b) = op.eval (twist p a) (twist p b) := by
  cases op with
  | plus => exact audit_cup_twist_add p a b
  | minus =>
    unfold AuditCupCochainOp.eval twist
    split <;> simp [sub_eq_add_neg,add_comm]

private theorem cupPieceCombine_left (op : AuditCupCochainOp) (f f' : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) (h : v.deg+w.deg+(r+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) (auditCupCochainCombine op f f') g v w h =
      op.eval (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v w h)
        (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f' g v w h) := by
  cases op with
  | plus =>
    unfold auditCupPiece auditCupCochainCombine AuditCupCochainOp.eval
    rw [map_add,LinearMap.add_apply,audit_cup_twist_add]
  | minus =>
    unfold auditCupPiece auditCupCochainCombine
    change twist _ (_ : (L.hom x z).X n) = AuditCupCochainOp.eval .minus _ _
    unfold AuditCupCochainOp.eval
    rw [map_sub,LinearMap.sub_apply]
    exact audit_cup_twist_combine .minus _ _ _

theorem audit_cup_scan_cochain_combine_left (op : AuditCupCochainOp) (f f' : TermsAt L r) (g : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) (h : v.deg+w.deg+(r+s)=n) :
    auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) (auditCupCochainCombine op f f') g v w h =
      op.eval (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v w h)
        (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f' g v w h) := by
  induction w with
  | nil => exact cupPieceCombine_left (k:=k) (L:=L) op f f' g v (.nil _) h
  | @cons i j p a w ih =>
    let V := v.append (.cons (y:=i) (z:=j) a (.nil i))
    have ht : V.deg+w.deg+(r+s)=n := by
      change (v.append (.cons a (.nil i))).deg+w.deg+(r+s)=n
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s) (auditCupCochainCombine op f f') g v a w h,
      audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s) f g v a w h,
      audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s) f' g v a w h,
      cupPieceCombine_left (k:=k) (L:=L) op f f' g v (.cons a w) h,ih V ht]
    cases op <;> simp only [AuditCupCochainOp.eval] <;> abel

theorem audit_walk_cup_cochain_combine_left (op : AuditCupCochainOp) (f f' : TermsAt L r) (g : TermsAt L s)
    (w : Walk L x z) (h : w.deg+(r+s)=n) :
    auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s) (auditCupCochainCombine op f f') g w h =
      op.eval (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s) f g w h)
        (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s) f' g w h) :=
  audit_cup_scan_cochain_combine_left (k:=k) (L:=L) op f f' g (.nil z) w
    (by rw [deg_nil,zero_add,h])

#print axioms audit_walk_cup_cochain_combine_left

private theorem cupPieceCombine_right (op : AuditCupCochainOp) (f : TermsAt L r) (g g' : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) (h : v.deg+w.deg+(r+s)=n) :
    auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f (auditCupCochainCombine op g g') v w h =
      op.eval (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g v w h)
        (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s) f g' v w h) := by
  cases op with
  | plus =>
    unfold auditCupPiece auditCupCochainCombine AuditCupCochainOp.eval
    rw [map_add,audit_cup_twist_add]
  | minus =>
    unfold auditCupPiece auditCupCochainCombine
    change twist _ (_ : (L.hom x z).X n) = AuditCupCochainOp.eval .minus _ _
    unfold AuditCupCochainOp.eval
    rw [map_sub]
    exact audit_cup_twist_combine .minus _ _ _

theorem audit_cup_scan_cochain_combine_right (op : AuditCupCochainOp) (f : TermsAt L r) (g g' : TermsAt L s)
    (v : Walk L y z) (w : Walk L x y) (h : v.deg+w.deg+(r+s)=n) :
    auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f (auditCupCochainCombine op g g') v w h =
      op.eval (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g v w h)
        (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g' v w h) := by
  induction w with
  | nil => exact cupPieceCombine_right (k:=k) (L:=L) op f g g' v (.nil _) h
  | @cons i j p a w ih =>
    let V := v.append (.cons (y:=i) (z:=j) a (.nil i))
    have ht : V.deg+w.deg+(r+s)=n := by
      change (v.append (.cons a (.nil i))).deg+w.deg+(r+s)=n
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    rw [audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s) f (auditCupCochainCombine op g g') v a w h,
      audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s) f g v a w h,
      audit_cup_scan_cons_exact (k:=k) (L:=L) (r:=r) (s:=s) f g' v a w h,
      cupPieceCombine_right (k:=k) (L:=L) op f g g' v (.cons a w) h,ih V ht]
    cases op <;> simp only [AuditCupCochainOp.eval] <;> abel

theorem audit_walk_cup_cochain_combine_right (op : AuditCupCochainOp) (f : TermsAt L r) (g g' : TermsAt L s)
    (w : Walk L x z) (h : w.deg+(r+s)=n) :
    auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s) f (auditCupCochainCombine op g g') w h =
      op.eval (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s) f g w h)
        (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s) f g' w h) :=
  audit_cup_scan_cochain_combine_right (k:=k) (L:=L) op f g g' (.nil z) w
    (by rw [deg_nil,zero_add,h])

#print axioms audit_walk_cup_cochain_combine_right

#print axioms audit_cup_twist_combine
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
