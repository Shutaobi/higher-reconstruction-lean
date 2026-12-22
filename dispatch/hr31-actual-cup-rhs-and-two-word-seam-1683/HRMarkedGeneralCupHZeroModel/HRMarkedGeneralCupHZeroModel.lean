import HigherReconstruction.HRMarkedGeneralCupHZeroBoundaries

/-!
# The set-level H⁰ cup on the original Model quotient

The original Model already has the correct relation on its classes.
The actual cycle cup preserves that relation on both inputs, so it
defines a canonical operation on those classes. No linear, unital or
graded comparison is asserted for an arbitrary abstract Model.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch.Model
open Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  (P : Model.{u,v,w,t} L)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6600

theorem audit_hzero_cup_class_congr {c c' d d' : Table.Walk.Cycle L 0}
    (hc : P.cls c = P.cls c') (hd : P.cls d = P.cls d') :
    P.cls (auditGeneralWalkCupCycle c d) = P.cls (auditGeneralWalkCupCycle c' d') := by
  have ec := (P.exactness c c').mp hc
  have ed := (P.exactness d d').mp hd
  calc
    P.cls (auditGeneralWalkCupCycle c d) = P.cls (auditGeneralWalkCupCycle c' d) :=
      (P.exactness _ _).mpr (audit_hzero_cohomologous_cup_left ec d)
    _ = P.cls (auditGeneralWalkCupCycle c' d') :=
      (P.exactness _ _).mpr (audit_hzero_cohomologous_cup_right c' ed)

def auditHZeroCup (a b : P.groups.X (-1)) : P.groups.X (-1) :=
  P.cls (auditGeneralWalkCupCycle (Classical.choose (P.onto a)) (Classical.choose (P.onto b)))

theorem audit_hzero_model_cup_mk (c d : Table.Walk.Cycle L 0) :
    P.auditHZeroCup (P.cls c) (P.cls d) = P.cls (auditGeneralWalkCupCycle c d) :=
  P.audit_hzero_cup_class_congr (Classical.choose_spec (P.onto (P.cls c)))
    (Classical.choose_spec (P.onto (P.cls d)))

theorem audit_hzero_model_cup_unique
    (m : P.groups.X (-1) → P.groups.X (-1) → P.groups.X (-1))
    (hm : ∀ c d : Table.Walk.Cycle L 0, m (P.cls c) (P.cls d) = P.cls (auditGeneralWalkCupCycle c d)) :
    m = P.auditHZeroCup := by
  funext a b
  obtain ⟨c,hc⟩ := P.onto a
  obtain ⟨d,hd⟩ := P.onto b
  rw [← hc,← hd,hm c d,P.audit_hzero_model_cup_mk c d]

#print axioms audit_hzero_cup_class_congr
#print axioms audit_hzero_model_cup_mk
#print axioms audit_hzero_model_cup_unique
end HigherReconstruction.PointRecovery.Morita.Hoch.Model
end
