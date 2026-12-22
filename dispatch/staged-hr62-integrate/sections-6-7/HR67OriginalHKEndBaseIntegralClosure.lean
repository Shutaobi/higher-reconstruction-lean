import HigherReconstruction.JHInput
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs

/-! # The original one-curve base as its own integral closure in its fraction ring

The project’s monic-root condition is read as the pinned Mathlib
`IsIntegralClosure` predicate on the same base (R). This does not
produce normality from the hypersurface equation or establish the NCCR.
-/

namespace HigherReconstruction.D5Contact.Formal.Geometry.Height

theorem Normal.selfIntegralClosureFrac {R : Type*} [CommRing R] (h : Normal R) :
    IsIntegralClosure R R (FractionRing R) := by
  letI : IsDomain R := h.1
  refine ⟨IsFractionRing.injective R (FractionRing R), ?_⟩
  intro x
  constructor
  · rintro ⟨p, hp, hpx⟩
    exact h.2 x p hp hpx
  · rintro ⟨y, rfl⟩
    exact isIntegral_algebraMap

#print axioms Normal.selfIntegralClosureFrac
end HigherReconstruction.D5Contact.Formal.Geometry.Height

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence

open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart

variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Fintype I] [IsLocalRing R] [IsDomain R]
  {E : Equation k I R}

theorem actualBaseIntegralClosure (X : Evidence E M) :
    IsIntegralClosure R R (FractionRing R) :=
  Height.Normal.selfIntegralClosureFrac X.normal

#print axioms actualBaseIntegralClosure

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence
