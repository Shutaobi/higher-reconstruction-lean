import HigherReconstruction.PaperJoins.Sec051OriginalCentreScalarSupportAndSandwich
import HigherReconstruction.PaperJoins.Sec051NativeFieldInjectiveResolutionPrefix

/- The actual native central prefix, separately archivable from the
high-dimensional terminal. Already passed its #print axioms in 1245. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt PrincipalExt.InjectiveRead
universe u

section Actual
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module k M] [IsScalarTower k R M]
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] cechKModule51

abbrev originalActualInjectivePrefix51 :=
  NativeFieldInjectivePrefix51 (Subalgebra.center R ((Standard.C R M).A k)) ((Standard.C R M).A k)

set_option maxRecDepth 6500 in
def originalNativeCentralInjectivePrefix51 : originalActualInjectivePrefix51 (k:=k) (R:=R) (M:=M) :=
  letI : Algebra k (Subalgebra.center R ((Standard.C R M).A k)) :=
    ((algebraMap R (Subalgebra.center R ((Standard.C R M).A k))).comp (algebraMap k R)).toAlgebra
  actualNativeFieldInjectivePrefix51
    (Subalgebra.center R ((Standard.C R M).A k)) ((Standard.C R M).A k) k

#print axioms originalNativeCentralInjectivePrefix51
end Actual
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
