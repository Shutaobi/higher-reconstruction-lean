import HigherReconstruction.HRMarkedGeneralCupRhsAssemble
import HigherReconstruction.HRMarkedGeneralCupOutputScan
import HigherReconstruction.HRMarkedGeneralCupScanSuffix

/-!
# Actual product of arbitrary original marked Walk cycles

Combine both differential calculations on the same explicit cochain.
This cycle needs no one-object Frame and does not assume an
isomorphism to any abstract P₀ Hochschild model.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x z : S} {r s n : ℤ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 7500

theorem audit_walk_output_eq_rhs_of_closed (f : TermsAt L r) (hf : Closed f) :
    (auditCupOutputDiff (k:=k) (L:=L) f : TermsAt L (r+1)) =
      (auditCupRhs (k:=k) (L:=L) f : TermsAt L (r+1)) := by
  funext a b n' w h
  have e : (w.deg+r)+1=n' := by omega
  cases e
  exact (audit_cup_output_diff_at (k:=k) (L:=L) f w (n:=w.deg+r) rfl).trans (hf w rfl)

theorem audit_general_walk_cup_closed (f : TermsAt L r) (g : TermsAt L s)
    (hf : Closed f) (hg : Closed g) :
    Closed (auditWalkCup (k:=k) (L:=L) f g) := by
  intro a b n' w h
  have H := audit_walk_cup_output_diff (k:=k) (L:=L) f g w h
  rw [audit_cup_output_diff_at (k:=k) (L:=L) (r:=r+s) (auditWalkCup (k:=k) (L:=L) f g) w h,
    audit_walk_output_eq_rhs_of_closed (k:=k) (L:=L) f hf,
    audit_walk_output_eq_rhs_of_closed (k:=k) (L:=L) g hg] at H
  exact H.trans (audit_general_walk_cup_rhs (k:=k) (L:=L) f g w (n:=n'+1) (by omega)).symm

def auditGeneralWalkCupCycle (c : Walk.Cycle L r) (d : Walk.Cycle L s) :
    Walk.Cycle L (r+s) :=
  ⟨auditWalkCup (k:=k) (L:=L) c.terms d.terms,
    audit_general_walk_cup_linear (k:=k) (L:=L) c.terms d.terms c.linear d.linear,
    audit_general_walk_cup_closed (k:=k) (L:=L) c.terms d.terms c.cycle d.cycle⟩

theorem audit_general_walk_cup_cycle_terms (c : Walk.Cycle L r) (d : Walk.Cycle L s)
    (w : Walk L x z) (h : w.deg+(r+s)=n) :
    (auditGeneralWalkCupCycle (k:=k) (L:=L) c d).terms w h =
      auditWalkCup (k:=k) (L:=L) c.terms d.terms w h := rfl

#print axioms audit_walk_output_eq_rhs_of_closed
#print axioms audit_general_walk_cup_closed
#print axioms audit_general_walk_cup_cycle_terms
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
