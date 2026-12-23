import HigherReconstruction.PeifferOrdEnhanced

/-! The actual one-sided realization required by the fixed-φ geometric
consequence. The enhanced image of the original module G, not the residue
field, generates by the NCCR's own three-bound. No full comparison path is
assumed; scalar extension and the quotient/split-completion descent are the
single-side geometric and Keller inputs in x. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Geometric
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
universe u v
attribute [local instance] neActual Corner.finite
variable {k T G : Type u} [Field k] [CommRing T] [Algebra k T]
    [IsLocalRing T] [IsNoetherianRing T] [AddCommGroup G] [Module k G]
    [Module T G] [IsScalarTower k T G] [Module.Finite T G] [Nontrivial G]
    [IsEmpty (Corner T G)] {K : Cat.Perfect.{u,v} k}
    {a : OrdinaryNCCR ((C T G).data k) T} (x : Geometric K a)

set_option maxHeartbeats 500000 in
theorem originalCompletedQuotientToSameDsg53 :
    Nonempty (Cat.Path (K.model (full ((C T G).data k))).Z x.sg) := by
  obtain ⟨p, hp⟩ := K.identify x.keller x.comparison.generator x.comparison.source
  obtain ⟨q⟩ := p.localize x.model (K.model (full ((C T G).data k))) hp
  obtain ⟨s⟩ := x.universal.recover (x.comparison.action a.period)
  exact ⟨q.symm.comp (s.path.comp (x.sg.B.exhaust (x.generates.replace x.comparison.iso)))⟩

#print axioms originalCompletedQuotientToSameDsg53
end HigherReconstruction.PeifferBar.Adjoined.Geometric
end