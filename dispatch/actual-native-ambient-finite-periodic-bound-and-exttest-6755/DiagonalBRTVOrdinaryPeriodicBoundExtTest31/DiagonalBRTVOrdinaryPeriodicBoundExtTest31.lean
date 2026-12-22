import HigherReconstruction.FCBound
import HigherReconstruction.PeifferExtTest

/-! A finite free syzygy bound feeds the existing ordinary ExtTest,
using only actual finite free slices. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable (k : Type u) [Field k] {S : Type u} [CommRing S] [Algebra k S] [IsNoetherianRing S]
open Recognition.Periodic (Bound cover bound_step)

theorem actualExtTest_of_periodicBound31 (n : ℕ) (M : Type u)
    [AddCommGroup M] [Module S M] [Module.Finite S M]
    (h : Bound S n M) : ExtTest.Test k S n M := by
  induction n generalizing M with
  | zero =>
    letI : Module.Free S M := h
    exact fun _ => Embedding.projective_lifts _
  | succ n ih =>
    obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' S M
    let N := LinearMap.ker p
    letI : Module.Finite S N := Module.Finite.of_injective N.subtype N.subtype_injective
    let e := cover p hp
    have hN : Bound S n N := bound_step h e
    have tN : ExtTest.Test k S n N := ih N hN
    exact (ExtTest.shift k n e.i e.p e.inj e.onto e.exactness).mpr tN

#print axioms actualExtTest_of_periodicBound31
end HigherReconstruction.FiniteQuotient
