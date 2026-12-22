import HigherReconstruction.HRMarkedGeneralCupRhsAssemble
import HigherReconstruction.HRMarkedGeneralCupOutputScan

/-!
# Full signed Leibniz of the original marked coboundary

The sign convention is d_output−rhs, exactly the one in the
original Walk.Cohomologous and signed relations. This equality is
for all homogeneous literal walks and all cochain degrees.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x z : S} {r s n : ℤ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200

def auditCupCoboundary (f : TermsAt L r) : TermsAt L (r+1) :=
  auditCupCochainCombine .minus (auditCupOutputDiff (k:=k) (L:=L) f) (auditCupRhs (k:=k) (L:=L) f)

private theorem auditCoboundaryTwistSub {G : Type*} [AddCommGroup G]
    (i : ℤ) (a b : G) : twist i (a-b) = twist i a-twist i b :=
  audit_cup_twist_combine .minus i a b

theorem audit_general_walk_cup_coboundary (f : TermsAt L r) (g : TermsAt L s)
    (w : Walk L x z) (h : w.deg+(r+s)=n) :
    auditCupCoboundary (k:=k) (L:=L) (auditWalkCup (k:=k) (L:=L) f g) w (n:=n+1) (by omega) =
      auditWalkCup (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupCoboundary (k:=k) (L:=L) f) g w
        (n:=n+1) (by omega) +
      twist r (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupCoboundary (k:=k) (L:=L) g) w
        (n:=n+1) (by omega)) := by
  have hc : w.deg+((r+s)+1)=n+1 := by omega
  have H := audit_general_walk_cup_rhs (k:=k) (L:=L) f g w (n:=n+1) (by omega)
  change auditCupRhs (k:=k) (L:=L) (auditWalkCup (k:=k) (L:=L) f g) w (n:=n+1) hc = _ at H
  change auditCupOutputDiff (k:=k) (L:=L) (auditWalkCup (k:=k) (L:=L) f g) w (n:=n+1) hc -
    auditCupRhs (k:=k) (L:=L) (auditWalkCup (k:=k) (L:=L) f g) w (n:=n+1) hc = _
  rw [audit_walk_cup_output_diff (k:=k) (L:=L) f g w h,H]
  unfold auditCupCoboundary
  simp only [audit_walk_cup_cochain_combine_left, audit_walk_cup_cochain_combine_right,
    AuditCupCochainOp.eval]
  rw [auditCoboundaryTwistSub]
  abel

theorem audit_cup_coboundary_value (f : TermsAt L r)
    (w : Walk L x z) (h : w.deg+r=n) :
    auditCupCoboundary (k:=k) (L:=L) f w (n:=n+1) (by omega) =
      (L.hom x z).d n (f w h) - rhs f w (congrArg (·+1) h) := by
  change auditCupOutputDiff (k:=k) (L:=L) f w (n:=n+1) (by omega) - rhs f w _ = _
  rw [audit_cup_output_diff_at (k:=k) (L:=L) f w h]

#print axioms audit_general_walk_cup_coboundary
#print axioms audit_cup_coboundary_value
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
