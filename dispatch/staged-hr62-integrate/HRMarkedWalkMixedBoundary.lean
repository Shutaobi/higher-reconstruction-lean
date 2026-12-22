import HigherReconstruction.DiagonalWalkDegree
import HigherReconstruction.HRMarkedWalkRhsLinear
import HigherReconstruction.HRMarkedWalkBoundaryRestriction

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} {F : L.Embedding M}
  {r n : ℤ} {x y : S}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

theorem audit_multilinear_term_mix (a b : k) {f g : TermsAt L r}
    (hf : Multilinear f) (hg : Multilinear g) : Multilinear (auditTermMix a b f g) := by
  intro x y z d p n v u h
  obtain ⟨F,hF⟩ := hf v u h
  obtain ⟨G,hG⟩ := hg v u h
  refine ⟨a • F + b • G, fun c => ?_⟩
  change a • Slot f v u h c + b • Slot g v u h c = _
  simp only [hF,hG,LinearMap.add_apply,LinearMap.smul_apply]

/-- Add/scale the actual signed closed representatives at each word. -/
def auditWalkCycleMix (a b : k) (c d : Walk.Cycle L r) : Walk.Cycle L r where
  terms := auditTermMix a b c.terms d.terms
  linear := audit_multilinear_term_mix a b c.linear d.linear
  cycle := by
    intro x y n u h
    change (L.hom x y).d n (a • c.terms u h + b • d.terms u h) =
      rhs (auditTermMix a b c.terms d.terms) u (congrArg (·+1) h)
    rw [map_add,map_smul,map_smul,c.cycle,d.cycle,audit_rhs_term_mix]

/-- The boundary formula uses the same degree −1 homotopies, combined
before applying the signed differential rather than after quotienting. -/
theorem audit_walk_mix_cohomologous (a b : k)
    {c e d g : Walk.Cycle L 0} (h₀ : Cohomologous c e) (h₁ : Cohomologous d g) :
    Cohomologous (auditWalkCycleMix a b c d) (auditWalkCycleMix a b e g) := by
  obtain ⟨s,hs,Hs⟩ := h₀
  obtain ⟨t,ht,Ht⟩ := h₁
  refine ⟨auditTermMix a b s t,audit_multilinear_term_mix a b hs ht,?_⟩
  intro x y n u h
  let e' : u.deg+0=n+1 := by omega
  change (a • c.terms u e' + b • d.terms u e') -
    (a • e.terms u e' + b • g.terms u e') =
    (L.hom x y).d n (a • s u h + b • t u h) -
      rhs (auditTermMix a b s t) u (congrArg (·+1) h)
  calc
    _ = a • (c.terms u e' - e.terms u e') + b • (d.terms u e' - g.terms u e') := by
      simp only [smul_sub,sub_eq_add_neg,neg_add,add_assoc,add_left_comm,add_comm]
    _ = a • ((L.hom x y).d n (s u h) - rhs s u (congrArg (·+1) h)) +
        b • ((L.hom x y).d n (t u h) - rhs t u (congrArg (·+1) h)) := by
      rw [Hs u h,Ht u h]
    _ = _ := by
      simp only [audit_rhs_term_mix,map_add,map_smul,smul_sub,sub_eq_add_neg,neg_add,
        add_assoc,add_left_comm,add_comm]

theorem audit_restrict_cycle_mix_terms (Q : Total F) (a b : k) (c d : Walk.Cycle M r)
    (u : Walk L x y) (h : u.deg+r=n) :
    (Cycle.restrict Q (auditWalkCycleMix a b c d)).terms u h =
      (auditWalkCycleMix a b (Cycle.restrict Q c) (Cycle.restrict Q d)).terms u h :=
  audit_pull_term_mix Q a b c.terms d.terms u h

/-- If the source has two specific homotopies relating the original
degree-zero representatives, the target has their literal pullbacks;
their linear combination is the same representative relation, not new
quotient data. -/
theorem audit_restrict_mixed_walk_boundaries (Q : Total F) (a b : k)
    {c e d g : Walk.Cycle M 0} (h₀ : Cohomologous c e) (h₁ : Cohomologous d g) :
    Cohomologous (auditWalkCycleMix a b (Cycle.restrict Q c) (Cycle.restrict Q d))
      (auditWalkCycleMix a b (Cycle.restrict Q e) (Cycle.restrict Q g)) :=
  audit_walk_mix_cohomologous a b (audit_pull_cohomologous Q h₀) (audit_pull_cohomologous Q h₁)

theorem audit_pull_term_mix_eq (Q : Total F) (a b : k) (f g : TermsAt M r) :
    pull Q (auditTermMix a b f g) = auditTermMix a b (pull Q f) (pull Q g) := by
  funext x y n u h
  exact audit_pull_term_mix Q a b f g u h

#print axioms audit_multilinear_term_mix
#print axioms auditWalkCycleMix
#print axioms audit_walk_mix_cohomologous
#print axioms audit_restrict_cycle_mix_terms
#print axioms audit_restrict_mixed_walk_boundaries
#print axioms audit_pull_term_mix_eq
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
