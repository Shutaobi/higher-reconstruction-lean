import HigherReconstruction.DiagonalWalkTransfer

/-!
# Degree-zero restriction of the actual signed boundary relation

The pulled witness is the original linear inverse on every hom
component. Its coboundary identity follows from the already proved
same-word rhs and output differential identities. No FullMap
induces field or cohomology-calculation input is used.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} {F : L.Embedding M}
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

theorem audit_hzero_restrict_cohomologous (q : Total F)
    {c d : Walk.Cycle M 0} (h : Cohomologous c d) :
    Cohomologous (Cycle.restrict q c) (Cycle.restrict q d) := by
  obtain ⟨G,hG,J⟩ := h
  let f : TermsAt L (-1) := pull q G
  have hf : Fits F (@f) G := pull_fits q G
  refine ⟨@f,Fits.linear (@hf) q hG,?_⟩
  intro a b n w hw
  have h0 : w.deg+0=n+1 := by omega
  have hM : (w.map F).deg+(-1)=n := by rw [deg_map,hw]
  apply (q a b (n+1)).injective
  rw [map_sub,map_sub,(Cycle.restrict_eq q c) w h0,(Cycle.restrict_eq q d) w h0,
    deriv_map,hf w hw,hf.map_rhs w (congrArg (·+1) hw)]
  exact J (w.map F) hM

#print axioms audit_hzero_restrict_cohomologous
end HigherReconstruction.PointRecovery.Morita.Table.Walk

namespace HigherReconstruction.PointRecovery.Morita.Hoch.Model
open Table.Walk
universe u v w s r t
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} {F : L.Embedding M}
  (P : Model.{u,v,w,r} L) (Q : Model.{u,v,s,t} M) (q : Total F)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

def auditHZeroRestrict (a : Q.groups.X (-1)) : P.groups.X (-1) :=
  P.cls (Cycle.restrict q (Classical.choose (Q.onto a)))

theorem audit_hzero_restrict_mk (c : Table.Walk.Cycle M 0) :
    P.auditHZeroRestrict Q q (Q.cls c) = P.cls (Cycle.restrict q c) := by
  let b := Classical.choose (Q.onto (Q.cls c))
  have e : Q.cls b=Q.cls c := Classical.choose_spec (Q.onto (Q.cls c))
  exact (P.exactness _ _).mpr
    (audit_hzero_restrict_cohomologous q ((Q.exactness b c).mp e))

theorem audit_hzero_restrict_agrees_full_map (H : FullMap F q P Q) (a : Q.groups.X (-1)) :
    H.run.run (-1) a = P.auditHZeroRestrict Q q a := by
  obtain ⟨c,rfl⟩ := Q.onto a
  rw [H.induces,audit_hzero_restrict_mk]

#print axioms audit_hzero_restrict_mk
#print axioms audit_hzero_restrict_agrees_full_map
end HigherReconstruction.PointRecovery.Morita.Hoch.Model
end
