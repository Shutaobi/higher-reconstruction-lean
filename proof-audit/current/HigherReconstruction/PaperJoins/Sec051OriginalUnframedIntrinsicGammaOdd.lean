import HigherReconstruction.PaperJoins.Sec051OriginalNativeCanonicalPrefixProjections
import HigherReconstruction.PaperJoins.Sec051OriginalLiteralGammaFractionMarkAndAction
import HigherReconstruction.PaperJoins.Sec051PropositionOnTheOriginalLiteralH0UnreducedDual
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

-- Share only the original INPUT constructed by the old original MCM
-- theorem. No new proof or chosen calibration is introduced.
def originalChosenGammaGeometricS51 :=
  originalMCMCoefficientProposition51 h p depth small res
    (originalChosenMCMFrame51 (M:=M) h p depth).2.2.2 ar ld

-- The actual original H^(-1) -> full native dual, with the original
-- parameter and actual canonical injective prefix already constructed.
-- The caller supplies neither s nor j/f/g nor any module structure.
def originalUnframedIntrinsicGammaOdd51 :=
  let P := _root_.HigherReconstruction.FiniteQuotient.Standard.target K
    (originalMCMFreeLocus51 h p (Depth.generator depth) small) res
  let t := (originalMCMParameterLift51 K h p (Depth.generator depth) small res).t
  let s := originalChosenGammaGeometricS51 h p depth small res ar ld
  @originalOddIntoActualGammaDual51 K R M iK iR ikR iLocal iNoeth iM iRM iFin ikM itower
    t P s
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

#print axioms originalChosenGammaGeometricS51
#print axioms originalUnframedIntrinsicGammaOdd51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
