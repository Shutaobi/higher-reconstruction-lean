import HigherReconstruction.PaperJoins.Sec051OriginalCentreScalarSupportAndSandwich
import HigherReconstruction.PaperJoins.Sec051OriginalCenterToBaseCechSameLayersAndAction
import HigherReconstruction.PaperJoins.Sec051LiteralH0JacPowerTorsionWithActualCentre
import HigherReconstruction.PaperJoins.Sec051ActualResolutionH1ToBaseCechWithOriginalAction

/- Uncompiled. The SAME original H0, central Jacobson ideal, t, geometric
odd comparison and arbitrary actual injective resolution (first terms).
The induced maps are obtained from actual lifted maps before passing to
cohomology. The only remaining external identification to Mathlib's old
Ext colimit is Stacks 47.8.2 (tag 0954), not an extra reconstruction axiom. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt PrincipalExt.InjectiveRead
universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {t : R} {P : Pack k ((Standard.C R M).A k)}
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] cechKModule51 actualGammaCoeffKModule51
variable (s : OriginalMCMCoefficientStatement51 k R M P t)

section Resolution
variable {E F G : Type u}
    [AddCommGroup E] [Module (Subalgebra.center R ((Standard.C R M).A k)) E] [AddCommGroup F] [Module (Subalgebra.center R ((Standard.C R M).A k)) F]
    [AddCommGroup G] [Module (Subalgebra.center R ((Standard.C R M).A k)) G]
    (j : ((Standard.C R M).A k) →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E) (f : E →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] F) (g : F →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] G)
    (hj : Function.Injective j)
    (h0 : LinearMap.ker f = LinearMap.range j)
    (h1 : LinearMap.ker g = LinearMap.range f)
    [Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) E]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
def originalLiteralIntrinsicH1Read51 : H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1 ≃ₗ[k] Loc.H t ((Standard.C R M).A k) := by
  letI : IsNoetherianRing (Subalgebra.center R ((Standard.C R M).A k)) := originalLiteralH0CentreIsNoetherian51 k R M
  exact actualGammaToBaseCechLinear51 (k:=k) (R:=R) (Z:=(Subalgebra.center R ((Standard.C R M).A k))) (B:=((Standard.C R M).A k)) t j f g hj h0 h1

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
/-- The full k-dual of the intrinsic support coefficient on the SAME
ordinary quotient and the same marked geometric odd module. -/
def originalOddIntoActualGammaDual51 :
    COS.H (full ((Standard.C R M).data k)) (-1) ≃ₗ[k] (H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1 →ₗ[k] k) :=
  (originalOddIntoLiteralH0Dual51 s).trans
    ((originalLiteralIntrinsicH1Read51 (t:=t) j f g hj h0 h1).symm.arrowCongr
      (LinearEquiv.refl k k))

#print axioms originalLiteralIntrinsicH1Read51
#print axioms originalOddIntoActualGammaDual51
end Resolution
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
