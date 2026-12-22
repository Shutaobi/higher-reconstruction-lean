import HigherReconstruction.HRMarkedGeneralCupHZeroModel
import HigherReconstruction.HRMarkedOriginalGraphCupConstructed
import HigherReconstruction.HRMarkedAuditHZeroRestriction
import HigherReconstruction.HRMarkedGeneralCupUnit

/-!
# Natural, unital original H⁰ product under literal restriction

The class map is defined by actual boundary descent, not supplied
as an arbitrary FullMap. The pointwise restriction formulas for
the very same cup and actual unit are enough to read their H⁰
class laws. No assumed multiplicativity of an abstract class map.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} {F : L.Embedding M} {r t : ℤ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 6600

private theorem actualGraphCupCycleTermsEq {c d : Walk.Cycle L r}
    (h : @c.terms = @d.terms) : c=d := by
  cases c
  cases d
  congr

theorem audit_original_cycle_cup_restrict (Q : Total F)
    (c : Walk.Cycle M r) (d : Walk.Cycle M t) :
    Cycle.restrict Q (auditGeneralWalkCupCycle c d) =
      auditGeneralWalkCupCycle (Cycle.restrict Q c) (Cycle.restrict Q d) := by
  apply actualGraphCupCycleTermsEq
  funext a b n w h
  exact (audit_general_cycle_cup_restrict_terms Q c d) w h

theorem audit_original_hzero_cycle_cup_left_unit (c : Walk.Cycle L 0) :
    auditGeneralWalkCupCycle (auditUnitCycle L) c=c := by
  apply actualGraphCupCycleTermsEq
  funext a b n w h
  exact audit_original_walk_cup_left_unit c.terms w h

theorem audit_original_hzero_cycle_cup_right_unit (c : Walk.Cycle L 0) :
    auditGeneralWalkCupCycle c (auditUnitCycle L)=c := by
  apply actualGraphCupCycleTermsEq
  funext a b n w h
  exact audit_original_walk_cup_right_unit c.terms w h

#print axioms audit_original_cycle_cup_restrict
#print axioms audit_original_hzero_cycle_cup_left_unit
#print axioms audit_original_hzero_cycle_cup_right_unit
end HigherReconstruction.PointRecovery.Morita.Table.Walk

namespace HigherReconstruction.PointRecovery.Morita.Hoch.Model
open Table.Walk
universe u v w s t d
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} {F : L.Embedding M}
  (P : Model.{u,v,w,t} L) (Q : Model.{u,v,s,d} M) (q : Total F)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6600

theorem audit_hzero_literal_restriction_preserves_cup (x y : Q.groups.X (-1)) :
    P.auditHZeroRestrict Q q (Q.auditHZeroCup x y) =
      P.auditHZeroCup (P.auditHZeroRestrict Q q x) (P.auditHZeroRestrict Q q y) := by
  obtain ⟨c,rfl⟩ := Q.onto x
  obtain ⟨d,rfl⟩ := Q.onto y
  rw [Q.audit_hzero_model_cup_mk,audit_hzero_restrict_mk,
    audit_hzero_restrict_mk,audit_hzero_restrict_mk,P.audit_hzero_model_cup_mk,
    audit_original_cycle_cup_restrict q]

theorem audit_hzero_literal_restriction_preserves_unit :
    P.auditHZeroRestrict Q q (Q.cls (auditUnitCycle M)) = P.cls (auditUnitCycle L) := by
  rw [audit_hzero_restrict_mk,audit_restrict_unit_cycle q]

theorem audit_hzero_model_left_unit (x : P.groups.X (-1)) :
    P.auditHZeroCup (P.cls (auditUnitCycle L)) x=x := by
  obtain ⟨c,rfl⟩ := P.onto x
  rw [P.audit_hzero_model_cup_mk,audit_original_hzero_cycle_cup_left_unit]

theorem audit_hzero_model_right_unit (x : P.groups.X (-1)) :
    P.auditHZeroCup x (P.cls (auditUnitCycle L))=x := by
  obtain ⟨c,rfl⟩ := P.onto x
  rw [P.audit_hzero_model_cup_mk,audit_original_hzero_cycle_cup_right_unit]

#print axioms audit_hzero_literal_restriction_preserves_cup
#print axioms audit_hzero_literal_restriction_preserves_unit
#print axioms audit_hzero_model_left_unit
#print axioms audit_hzero_model_right_unit
end HigherReconstruction.PointRecovery.Morita.Hoch.Model
end
