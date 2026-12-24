import HigherReconstruction.PaperJoins.Sec051OriginalOddModuleToFullIntrinsicGammaDualOnLiteralH0
import HigherReconstruction.PaperJoins.Sec051ActualGammaReadLawsAndMarkedDual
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
set_option synthInstance.maxHeartbeats 140000 in
set_option profiler true in
omit [IsLocalRing R] in
theorem originalIntrinsicH1ReadLaws51 :
    ActualGammaReadLaws51 (k:=k) (R:=R) (Z:=(Subalgebra.center R ((Standard.C R M).A k))) (B:=((Standard.C R M).A k)) t j f g h1
      (originalLiteralIntrinsicH1Read51 (t:=t) j f g hj h0 h1) := by
  letI : IsNoetherianRing (Subalgebra.center R ((Standard.C R M).A k)) := originalLiteralH0CentreIsNoetherian51 k R M
  exact actualGammaReadLawsCanonical51 (k:=k) (R:=R) (Z:=(Subalgebra.center R ((Standard.C R M).A k))) (B:=((Standard.C R M).A k)) t j f g hj h0 h1

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
abbrev originalIntrinsicH1ReadAtFraction51 :=
  (originalIntrinsicH1ReadLaws51 (t:=t) j f g hj h0 h1).1

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
abbrev originalIntrinsicH1Action51 :=
  (originalIntrinsicH1ReadLaws51 (t:=t) j f g hj h0 h1).2

#print axioms originalIntrinsicH1ReadLaws51
end Resolution
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
