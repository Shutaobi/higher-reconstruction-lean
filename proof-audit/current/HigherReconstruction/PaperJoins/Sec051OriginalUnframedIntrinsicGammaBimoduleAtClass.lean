import HigherReconstruction.PaperJoins.Sec051OriginalUnframedIntrinsicGammaOddMark
import HigherReconstruction.PaperJoins.Sec051OriginalLiteralH0IntrinsicGammaBimoduleAtClass
import HigherReconstruction.PaperJoins.Sec051GenericNativeOddPointEndAndNormalization
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt PrincipalExt.InjectiveRead
universe u
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
variable {K S R M : Type u} [iK : Field K]
variable [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
variable [iR : CommRing R] [iLocal : IsLocalRing R] [iNoeth : IsNoetherianRing R] [IsDomain R] [Algebra S R]
variable [iM : AddCommGroup M] [iRM : Module R M] [iFin : Module.Finite R M]
variable [Module S M] [IsScalarTower S R M]
variable [Algebra K S] [ikR : Algebra K R] [ikM : Module K M] [IsScalarTower K S R]
variable [IsScalarTower K S M] [itower : IsScalarTower K R M] [IsAdicComplete (maximalIdeal R) R]
variable (h : Hyp S R)
variable (p : Depth.Parameters S 4)
variable (depth : Depth.AtLeast R (Module.End R (R × M)) 3)
variable (small : DimensionAtMostOne (singularPrimes R))
variable (res : Function.Surjective (algebraMap K (R ⧸ maximalIdeal R)))
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] cechKModule51 actualGammaCoeffKModule51

variable (ar : Nontrivial ((Standard.C R M).A K) →
  ((originalChosenMCMFrame51 (M:=M) h p depth).2.2.2).AR
    (AlgEquiv.refl : Stable R M ≃ₐ[K] Stable R M)
    (Standard.source K (originalMCMFreeLocus51 h p (Depth.generator depth) small) res).chart)
variable (ld : Nontrivial ((Standard.C R M).A K) →
  (originalMCMParameterLift51 K h p (Depth.generator depth) small res).Stacks
    (Matlis.Hull.build res))

-- Existing native quotient, with the canonical chosen resolution's
-- actual E,F,G and proof-specific module aliases.
abbrev OriginalChosenGammaH151 (t : R) :=
  @H1 (Subalgebra.center R ((Standard.C R M).A K))
    (OriginalChosenNativeE51 (k:=K) (R:=R) (M:=M))
    (OriginalChosenNativeF51 (k:=K) (R:=R) (M:=M))
    (OriginalChosenNativeG51 (k:=K) (R:=R) (M:=M))
    inferInstance
    (originalChosenNativeEGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeEModule51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeFGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeFModule51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeGGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeGModule51 (k:=K) (R:=R) (M:=M))
    (algebraMap R (Subalgebra.center R ((Standard.C R M).A K)) t)
    (originalChosenNativeF51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeG51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeH151 (k:=K) (R:=R) (M:=M))

abbrev originalChosenGammaH1KModule51 (t : R) :=
  @actualGammaCoeffKModule51 K R (Subalgebra.center R ((Standard.C R M).A K))
    (OriginalChosenNativeE51 (k:=K) (R:=R) (M:=M))
    (OriginalChosenNativeF51 (k:=K) (R:=R) (M:=M))
    (OriginalChosenNativeG51 (k:=K) (R:=R) (M:=M))
    iK iR inferInstance ikR inferInstance
    (originalChosenNativeEGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeEModule51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeFGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeFModule51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeGGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeGModule51 (k:=K) (R:=R) (M:=M))
    t
    (originalChosenNativeF51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeG51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeH151 (k:=K) (R:=R) (M:=M))

def originalChosenGammaSandwich51 (t : R) (a b : ((Standard.C R M).A K)) :=
  @intrinsicGammaSandwich51 K R M iK iR ikR iM iRM ikM itower
    t
    (OriginalChosenNativeE51 (k:=K) (R:=R) (M:=M))
    (OriginalChosenNativeF51 (k:=K) (R:=R) (M:=M))
    (OriginalChosenNativeG51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeEGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeEModule51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeFGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeFModule51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeGGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeGModule51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeJ51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeF51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeG51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeHJ51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeH051 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeH151 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeEInjective51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeFInjective51 (k:=K) (R:=R) (M:=M))
    a b

-- Every original odd vector and every class in that SAME chosen quotient.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 140000 in
def originalUnframedIntrinsicGammaBimoduleAt51
    (a b : ((Standard.C R M).A K))
    (x : COS.H (full ((Standard.C R M).data K)) (-1))
    (z : OriginalChosenGammaH151 (K:=K) (R:=R) (M:=M)
      (originalMCMParameterLift51 K h p (Depth.generator depth) small res).t) :=
  let P := _root_.HigherReconstruction.FiniteQuotient.Standard.target K
    (originalMCMFreeLocus51 h p (Depth.generator depth) small) res
  let t := (originalMCMParameterLift51 K h p (Depth.generator depth) small res).t
  let s := originalChosenGammaGeometricS51 h p depth small res ar ld
  @originalIntrinsicGammaBimoduleAt51 K R M iK iR ikR iLocal iNoeth iM iRM iFin ikM itower
    t
    (OriginalChosenNativeE51 (k:=K) (R:=R) (M:=M))
    (OriginalChosenNativeF51 (k:=K) (R:=R) (M:=M))
    (OriginalChosenNativeG51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeEGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeEModule51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeFGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeFModule51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeGGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeGModule51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeJ51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeF51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeG51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeHJ51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeH051 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeH151 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeEInjective51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeFInjective51 (k:=K) (R:=R) (M:=M))
    P s a b x z

#print axioms originalChosenGammaSandwich51
#print axioms originalUnframedIntrinsicGammaBimoduleAt51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
