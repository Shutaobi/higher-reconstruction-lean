import HigherReconstruction.PaperJoins.Sec051GenericLiteralIdentityCechTarget

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M]
    [IsScalarTower k R M]

/-- This is the real word H⁰ ring, its original R-algebra instance, and
the actual identity marking. No instance is transported across an arbitrary equivalence. -/
def originalMCMLiteralCechTarget51 (P : Pack k ((Standard.C R M).A k)) (t : R) : Type u :=
  literalIdentityCechTarget51 (k:=k) (R:=R) (Λ:=Module.End R (R × M))
    ((Standard.C R M).data k) (ρ:=inferInstanceAs (Algebra R ((Standard.C R M).A k)))
    P t (Clean R ((Standard.C R M).A k))

#print axioms originalMCMLiteralCechTarget51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
