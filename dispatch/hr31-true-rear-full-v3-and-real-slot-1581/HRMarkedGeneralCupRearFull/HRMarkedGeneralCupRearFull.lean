import HigherReconstruction.HRMarkedGeneralCupRearScan
import HigherReconstruction.HRMarkedWalkLastShape

/-!
# Full last outer face compatibility on the actual Walk

The empty walk has no rear face. On a nonempty walk the same last
arrow factors out of the proved scan, and the terminal right-empty
cut is zero. This is the rear component, not the internal faces.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S} {p r s n : ℤ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

private theorem rearMulInitialCut (f : TermsAt L r) (g : TermsAt L s)
    (u : Walk L y z) (a : (L.hom x y).X p) {i j : ℤ}
    (e : (Walk.nil (L:=L) z).deg+u.deg+(r+s)=i)
    (e' : (Walk.nil (L:=L) z).deg+u.deg+(r+s)=j) (h : i+p=n) (h' : j+p=n) :
    L.m h (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) u e) a =
      L.m h' (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) u e') a := by
  subst i
  subst j
  rfl

theorem audit_general_walk_cup_rear (f : TermsAt L r) (g : TermsAt L s)
    (w : Walk L x z) (h : w.deg+((r+s)+1)=n) :
    auditCupRear (k:=k) (L:=L) (r:=r+s) (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s) f g) w h =
      twist r (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s+1) f
        (auditCupRear (k:=k) (L:=L) (r:=s) g) w (n:=n) (by omega)) := by
  cases auditLastShape w with
  | nil =>
    have hn : 0+((r+s)+1)=n := h
    have h₀ : 0+0+(r+(s+1))=n := by omega
    rw [audit_cup_rear_empty (k:=k) (L:=L) (r:=r+s) _ x hn]
    change 0 = twist r (auditCupPiece (k:=k) (L:=L) (r:=r) (s:=s+1) f
      (auditCupRear (k:=k) (L:=L) (r:=s) g) (.nil x) (.nil x) h₀)
    rw [audit_general_cup_rear_empty_cut (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil x) h₀,
      DiagonalEnriched.twist_zero]
  | @snoc y z p₀ u a =>
    let W := u.append (.cons a (.nil x))
    let m := u.deg+(r+s)
    let m' := (Walk.nil (L:=L) z).deg+u.deg+(r+s)
    have em : m+p₀=n := by
      dsimp [m]
      rw [deg_append,deg_cons,deg_nil] at h
      omega
    have emEq : m'=m := by
      change 0+u.deg+(r+s)=u.deg+(r+s)
      rw [zero_add]
    have em' : m'+p₀=n := (congrArg (·+p₀) emEq).trans em
    have hW : W.deg+((r+s)+1)=n := h
    have ep : (Walk.nil (L:=L) z).deg+W.deg+(r+(s+1))=n := by
      rw [deg_nil,zero_add]
      omega
    rw [audit_cup_rear_appended_one (k:=k) (L:=L) (r:=r+s)
      (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s) f g) u a h]
    change -twist m (L.m em (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) u
      (show (Walk.nil (L:=L) z).deg+u.deg+(r+s)=m from emEq)) a) =
        twist r (auditCupScan (k:=k) (L:=L) (r:=r) (s:=s+1)
          f (auditCupRear (k:=k) (L:=L) (r:=s) g) (.nil z) W ep)
    refine (congrArg Neg.neg (congrArg₂ twist emEq.symm ?_)).trans
      (audit_general_cup_rear_scan (k:=k) (L:=L) (r:=r) (s:=s) f g (.nil z) u a ep).symm
    exact rearMulInitialCut (k:=k) (L:=L) (r:=r) (s:=s) f g u a emEq rfl em em'

#print axioms audit_general_walk_cup_rear
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
