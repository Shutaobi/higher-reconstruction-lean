import HigherReconstruction.PaperJoins.Sec051OriginalNativeCentralInjectivePrefix
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt PrincipalExt.InjectiveRead
universe u
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module k M] [IsScalarTower k R M]
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51

-- All projections refer to the SAME already proved canonical prefix. The
-- inferred types here are the literal field types, with their actual
-- dependent module structures, not fresh chosen instances.
abbrev originalChosenNativePrefix51 :=
  originalNativeCentralInjectivePrefix51 (k:=k) (R:=R) (M:=M)

abbrev OriginalChosenNativeE51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).E
abbrev OriginalChosenNativeF51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).F
abbrev OriginalChosenNativeG51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).G

abbrev originalChosenNativeEGroup51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).EGroup
abbrev originalChosenNativeEModule51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).EModule
abbrev originalChosenNativeEInjective51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).EInjective
abbrev originalChosenNativeFGroup51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).FGroup
abbrev originalChosenNativeFModule51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).FModule
abbrev originalChosenNativeFInjective51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).FInjective
abbrev originalChosenNativeGGroup51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).GGroup
abbrev originalChosenNativeGModule51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).GModule

abbrev originalChosenNativeJ51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).j
abbrev originalChosenNativeF51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).f
abbrev originalChosenNativeG51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).g
abbrev originalChosenNativeHJ51 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).hj
abbrev originalChosenNativeH051 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).h0
abbrev originalChosenNativeH151 := (originalChosenNativePrefix51 (k:=k) (R:=R) (M:=M)).h1

#print axioms originalChosenNativeJ51
#print axioms originalChosenNativeH051
#print axioms originalChosenNativeH151
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
