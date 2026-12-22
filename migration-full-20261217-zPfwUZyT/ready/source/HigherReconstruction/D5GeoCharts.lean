import HigherReconstruction.D5GeoKLM

/-!
# Comparing two graded semiuniversal-base charts

Both charts read off the singular fibres on the same abstract base.
Consequently the transition preserves the reflection discriminant.
The external analytic input is only the nonlinear lift from KLM.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

variable {K : Type*} [Field K]

open Topology
variable {B U : Type*} {Q : QuotientMap K B} {δ : K → U → U} {singular : U → Prop}

structure Chart (Q : QuotientMap K B) (δ : K → U → U) (singular : U → Prop) where
  marking : U ≃ B
  graded : ∀ s u, marking (δ s u) = Q.dilation s (marking u)
  locus : ∀ u, Q.disc (marking u) ↔ singular u

namespace Chart
variable (a b : Chart Q δ singular)

def change : B ≃ B := a.marking.symm.trans b.marking

theorem preserves : ∀ x, Q.disc (a.change b x) ↔ Q.disc x := by
  intro x
  obtain ⟨u,rfl⟩ := a.marking.surjective x
  rw [change,Equiv.trans_apply,Equiv.symm_apply_apply,a.locus,b.locus]

theorem scales : Q.Graded (a.change b) := by
  intro s x
  obtain ⟨u,rfl⟩ := a.marking.surjective x
  rw [← a.graded,change,Equiv.trans_apply,Equiv.trans_apply,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply,b.graded]

variable [CharZero K] [TopologicalSpace K] [TopologicalSpace B] [T2Space B]
  [(𝓝[≠] (0:K)).NeBot]

theorem comparison {hol : (B ≃ B) → Prop}
    (hc : Continuous Q.proj) (klm : Q.KLM hol) (hh : hol (a.change b)) :
    ∃ L : GL K, (∀ v, Q.proj (L v) = a.change b (Q.proj v)) ∧
      Normalizes L ∧ SignedScalar L := by
  obtain ⟨L,hp,hw⟩ := Q.derivative hc (a.scales b) (Q.lifted klm hh (a.preserves b))
  exact ⟨L,hp,hw,normalizer hw⟩

end Chart

end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
