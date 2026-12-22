import HigherReconstruction.HRMarkedGeneralCupCoboundary
import HigherReconstruction.HRMarkedGeneralCupCycle
import HigherReconstruction.DiagonalWalkModel

/-!
# Original H⁰ boundary compatibility on arbitrary marked categories

Use the same actual witnesses in the original Cohomologous relation.
Multiplying either on the left or on the right gives the literal cup
of that witness with the unchanged closed cycle. No comparison to
an abstract Hochschild model is needed for this boundary statement.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {r s : ℤ}
set_option maxHeartbeats 3600000
set_option maxRecDepth 7700

private theorem audit_cup_closed_coboundary_zero_form (f : TermsAt L r) (hf : Closed f) :
    (auditCupCoboundary (k:=k) (L:=L) f : TermsAt L (r+1)) =
    (@auditCupCochainCombine k ‹Field k› S L (r+1) AuditCupCochainOp.minus
      (auditCupRhs (k:=k) (L:=L) f) (auditCupRhs (k:=k) (L:=L) f) : TermsAt L (r+1)) := by
  unfold auditCupCoboundary
  rw [audit_walk_output_eq_rhs_of_closed (k:=k) (L:=L) f hf]

theorem audit_cup_coboundary_when_right_closed
    (f : TermsAt L r) (g : TermsAt L s) (hg : Closed g)
    {a b : S} {n : ℤ} (w : Walk L a b) (h : w.deg+(r+s)=n) :
    auditCupCoboundary (k:=k) (L:=L) (auditWalkCup (k:=k) (L:=L) f g) w (n:=n+1) (by omega) =
      auditWalkCup (k:=k) (L:=L) (r:=r+1) (s:=s) (auditCupCoboundary (k:=k) (L:=L) f) g w
        (n:=n+1) (by omega) := by
  have H := audit_general_walk_cup_coboundary (k:=k) (L:=L) f g w h
  rw [audit_cup_closed_coboundary_zero_form (k:=k) (L:=L) g hg,
    audit_walk_cup_cochain_combine_right .minus,AuditCupCochainOp.eval,
    sub_self,DiagonalEnriched.twist_zero,add_zero] at H
  exact H

theorem audit_cup_coboundary_when_left_closed
    (f : TermsAt L r) (g : TermsAt L s) (hf : Closed f)
    {a b : S} {n : ℤ} (w : Walk L a b) (h : w.deg+(r+s)=n) :
    auditCupCoboundary (k:=k) (L:=L) (auditWalkCup (k:=k) (L:=L) f g) w (n:=n+1) (by omega) =
      twist r (auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s+1) f (auditCupCoboundary (k:=k) (L:=L) g) w
        (n:=n+1) (by omega)) := by
  have H := audit_general_walk_cup_coboundary (k:=k) (L:=L) f g w h
  rw [audit_cup_closed_coboundary_zero_form (k:=k) (L:=L) f hf,
    audit_walk_cup_cochain_combine_left .minus,AuditCupCochainOp.eval,sub_self,zero_add] at H
  exact H

private theorem audit_hzero_boundary_exact_difference (c e : Walk.Cycle L 0)
    (q : TermsAt L (-1))
    (hq : ∀ {a b : S} {n : ℤ} (w : Walk L a b) (h : w.deg+(-1)=n),
      c.terms w (n:=n+1) (by omega) - e.terms w (n:=n+1) (by omega) =
      (L.hom a b).d n (q w h) - rhs q w (congrArg (·+1) h)) :
    (auditCupCochainCombine .minus c.terms e.terms : TermsAt L 0) =
      (auditCupCoboundary (k:=k) (L:=L) (r:=-1) q : TermsAt L 0) := by
  funext a b n w hw
  let m := w.deg+(-1)
  have e₀ : m+1=n := by dsimp [m]; omega
  cases e₀
  exact (hq w (n:=m) rfl).trans (audit_cup_coboundary_value (k:=k) (L:=L) q w (n:=m) rfl).symm

theorem audit_hzero_cohomologous_cup_left {c e : Walk.Cycle L 0}
    (hc : Cohomologous c e) (d : Walk.Cycle L 0) :
    Cohomologous (auditGeneralWalkCupCycle (k:=k) (L:=L) c d)
      (auditGeneralWalkCupCycle (k:=k) (L:=L) e d) := by
  obtain ⟨q,hq,eq⟩ := hc
  have hdiff := audit_hzero_boundary_exact_difference (k:=k) (L:=L) c e q (@eq)
  refine ⟨auditWalkCup (k:=k) (L:=L) (r:=-1) (s:=0) q d.terms,
    audit_general_walk_cup_linear (k:=k) (L:=L) q d.terms hq d.linear,?_⟩
  intro a b n w hn
  have h₀ : w.deg+((0:ℤ)+0)=n+1 := by omega
  have h₁ : w.deg+((-1:ℤ)+0)=n := by omega
  have H := audit_walk_cup_cochain_combine_left (k:=k) (L:=L) .minus c.terms e.terms d.terms w h₀
  rw [hdiff] at H
  have D := audit_cup_coboundary_when_right_closed (k:=k) (L:=L) q d.terms d.cycle w h₁
  change auditWalkCup (k:=k) (L:=L) c.terms d.terms w h₀ -
      auditWalkCup (k:=k) (L:=L) e.terms d.terms w h₀ = _
  exact H.symm.trans (D.symm.trans (audit_cup_coboundary_value (k:=k) (L:=L)
    (auditWalkCup (k:=k) (L:=L) q d.terms) w h₁))

theorem audit_hzero_cohomologous_cup_right (c : Walk.Cycle L 0)
    {d e : Walk.Cycle L 0} (hd : Cohomologous d e) :
    Cohomologous (auditGeneralWalkCupCycle (k:=k) (L:=L) c d)
      (auditGeneralWalkCupCycle (k:=k) (L:=L) c e) := by
  obtain ⟨q,hq,eq⟩ := hd
  have hdiff := audit_hzero_boundary_exact_difference (k:=k) (L:=L) d e q (@eq)
  refine ⟨auditWalkCup (k:=k) (L:=L) (r:=0) (s:=-1) c.terms q,
    audit_general_walk_cup_linear (k:=k) (L:=L) c.terms q c.linear hq,?_⟩
  intro a b n w hn
  have h₀ : w.deg+((0:ℤ)+0)=n+1 := by omega
  have h₁ : w.deg+((0:ℤ)+(-1))=n := by omega
  have H := audit_walk_cup_cochain_combine_right (k:=k) (L:=L) .minus c.terms d.terms e.terms w h₀
  rw [hdiff] at H
  have D := audit_cup_coboundary_when_left_closed (k:=k) (L:=L) c.terms q c.cycle w h₁
  have D' : auditCupCoboundary (k:=k) (L:=L) (auditWalkCup (k:=k) (L:=L) c.terms q)
      w (n:=n+1) (by omega) =
      auditWalkCup (k:=k) (L:=L) c.terms (auditCupCoboundary (k:=k) (L:=L) q) w h₀ := by
    simpa [twist] using D
  change auditWalkCup (k:=k) (L:=L) c.terms d.terms w h₀ -
      auditWalkCup (k:=k) (L:=L) c.terms e.terms w h₀ = _
  exact H.symm.trans (D'.symm.trans (audit_cup_coboundary_value (k:=k) (L:=L)
    (auditWalkCup (k:=k) (L:=L) c.terms q) w h₁))

#print axioms audit_cup_coboundary_when_right_closed
#print axioms audit_cup_coboundary_when_left_closed
#print axioms audit_hzero_cohomologous_cup_left
#print axioms audit_hzero_cohomologous_cup_right
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
