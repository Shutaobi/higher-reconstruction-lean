import HigherReconstruction.PaperJoins.Sec051OriginalUnframedIntrinsicGammaBimoduleAtClass
import HigherReconstruction.PaperJoins.Sec053OrdinaryHHFullDualActions
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open ResidueDual ResidueDual.Series
open CechSupport CechSupport.Lift.OriginalReductionPC CentreAtMCM
attribute [local instance] Series.isLocal Series.isNoetherian cechKModule51
universe u
section Native
open PrincipalExt PrincipalExt.InjectiveRead
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] actualGammaCoeffKModule51
variable {k R M : Type u} [iK : Field k] [iR : CommRing R] [ikR : Algebra k R]
    [iLocal : IsLocalRing R] [iNoeth : IsNoetherianRing R] [iM : AddCommGroup M]
    [iRM : Module R M] [iFin : Module.Finite R M] [ikM : Module k M]
    [itower : IsScalarTower k R M]
variable {t : R} {P : Pack k ((Standard.C R M).A k)}

/-- Uses the canonical native H¹ prefix, not any caller-supplied coefficient
identification. Its odd comparison is exactly from §5.1. -/
abbrev NativeGammaOmega52 (t : R) :=
    letI := originalChosenGammaH1KModule51 (K:=k) (R:=R) (M:=M) t
    OriginalChosenGammaH151 (K:=k) (R:=R) (M:=M) t →ₗ[k] k

set_option maxRecDepth 10000 in
def originalNativeFullOddRead52 (s : OriginalMCMCoefficientStatement51 k R M P t) :
    COS.H (full ((Standard.C R M).data k)) (-1) ≃ₗ[k]
      NativeGammaOmega52 (k:=k) (R:=R) (M:=M) t :=
    @originalOddIntoActualGammaDual51 k R M iK iR ikR iLocal iNoeth iM iRM iFin ikM itower
      t P s
      (OriginalChosenNativeE51 (k:=k) (R:=R) (M:=M))
      (OriginalChosenNativeF51 (k:=k) (R:=R) (M:=M))
      (OriginalChosenNativeG51 (k:=k) (R:=R) (M:=M))
      (originalChosenNativeEGroup51 (k:=k) (R:=R) (M:=M))
      (originalChosenNativeEModule51 (k:=k) (R:=R) (M:=M))
      (originalChosenNativeFGroup51 (k:=k) (R:=R) (M:=M))
      (originalChosenNativeFModule51 (k:=k) (R:=R) (M:=M))
      (originalChosenNativeGGroup51 (k:=k) (R:=R) (M:=M))
      (originalChosenNativeGModule51 (k:=k) (R:=R) (M:=M))
      (originalChosenNativeJ51 (k:=k) (R:=R) (M:=M))
      (originalChosenNativeF51 (k:=k) (R:=R) (M:=M))
      (originalChosenNativeG51 (k:=k) (R:=R) (M:=M))
      (originalChosenNativeHJ51 (k:=k) (R:=R) (M:=M))
      (originalChosenNativeH051 (k:=k) (R:=R) (M:=M))
      (originalChosenNativeH151 (k:=k) (R:=R) (M:=M))
      (originalChosenNativeEInjective51 (k:=k) (R:=R) (M:=M))

/-- A separately typed composition; the coefficient has the exact native H¹
carrier rather than a metavariable to determine by unfolding the actual H⁰. -/
def originalNativeGammaCoefficient52 (s : OriginalMCMCoefficientStatement51 k R M P t) :
    Omega k P.R ≃ₗ[k] NativeGammaOmega52 (k:=k) (R:=R) (M:=M) t :=
  s.geometric.e.symm.trans (originalNativeFullOddRead52 s)


end Native
#print axioms originalNativeFullOddRead52
#print axioms originalNativeGammaCoefficient52
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
