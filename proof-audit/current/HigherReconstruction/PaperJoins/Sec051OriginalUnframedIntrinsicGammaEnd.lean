import HigherReconstruction.PaperJoins.Sec051OriginalUnframedIntrinsicGammaBimoduleAtClass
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

-- Direct end-ring from the original M and genuine odd point actions.
-- No actual standalone CechToActualDualSides51 Prop is elaborated.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 140000 in
def originalUnframedIntrinsicGammaEnd51 :=
  let P := _root_.HigherReconstruction.FiniteQuotient.Standard.target K
    (originalMCMFreeLocus51 h p (Depth.generator depth) small) res
  let t := (originalMCMParameterLift51 K h p (Depth.generator depth) small res).t
  let s := originalChosenGammaGeometricS51 h p depth small res ar ld
  let X := OriginalChosenGammaH151 (K:=K) (R:=R) (M:=M) t
  let iX : AddCommGroup X := inferInstance
  let mX : Module K X := originalChosenGammaH1KModule51 (K:=K) (R:=R) (M:=M) t
  let odd := originalUnframedIntrinsicGammaOdd51 h p depth small res ar ld
  let act := originalChosenGammaSandwich51 (K:=K) (R:=R) (M:=M) t
  @oddPointNativeEnd51 K R (Stable R M) (Module.End R (R × M))
    (Clean R ((Standard.C R M).A K)) X
    iK iR ikR inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance iX mX
    ((Standard.C R M).data K) P (Standard.actual (T:=R) (M:=M) K) t s odd act
    (fun a b x z => originalUnframedIntrinsicGammaBimoduleAt51 h p depth small res ar ld a b x z)

#print axioms originalUnframedIntrinsicGammaEnd51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
