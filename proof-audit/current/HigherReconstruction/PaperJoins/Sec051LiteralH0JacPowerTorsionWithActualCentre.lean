import HigherReconstruction.PaperJoins.Sec051OriginalCentreScalarSupportAndSandwich
import HigherReconstruction.PaperJoins.Sec051OriginalJacPowerTorsionAndActualInjectiveLifts
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open PrincipalExt.InjectiveRead
universe u
/-- Exactly the original statement's ideal-power torsion predicate, with
membership elaborated on an abstract ring, not on a giant H0 subtype. -/
def idealPowerKills51 {Z V : Type u} [CommRing Z] [AddCommGroup V] [Module Z V] (J : Ideal Z) (x : V) : Prop :=
  ∃ n : ℕ, ∀ z : Z, z ∈ J^n → z • x = 0
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {t : R} {P : Pack k ((Standard.C R M).A k)}
set_option maxHeartbeats 1400000 in
theorem originalLiteralH0JacTorsion51 (s : OriginalMCMCoefficientStatement51 k R M P t)
    {V : Type u} [AddCommGroup V] [Module (Subalgebra.center R ((Standard.C R M).A k)) V] (x : V) :
    x ∈ gam (Z:=Subalgebra.center R ((Standard.C R M).A k)) (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) V ↔
    idealPowerKills51 (Z:=Subalgebra.center R ((Standard.C R M).A k)) (centreJac51 R ((Standard.C R M).A k)) x := by
  letI : IsNoetherianRing (Subalgebra.center R ((Standard.C R M).A k)) := originalLiteralH0CentreIsNoetherian51 k R M
  exact originalJacPowerTorsionIff51 (Z:=Subalgebra.center R ((Standard.C R M).A k)) (M:=V) _ _ (originalLiteralH0SupportOfOdd51 s) x
#print axioms originalLiteralH0JacTorsion51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
