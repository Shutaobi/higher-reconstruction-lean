import HigherReconstruction.PaperJoins.Sec051OriginalUnframedIntrinsicGammaOdd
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

-- Literal cycle type and fraction witness for the SAME chosen prefix.
-- No fresh typeclass search for E/F/G: use the proven typed projections.
abbrev OriginalChosenGammaCycle51 (t : R) :=
  @Z1 (Subalgebra.center R ((Standard.C R M).A K))
    (OriginalChosenNativeF51 (k:=K) (R:=R) (M:=M))
    (OriginalChosenNativeG51 (k:=K) (R:=R) (M:=M))
    inferInstance
    (originalChosenNativeFGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeFModule51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeGGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeGModule51 (k:=K) (R:=R) (M:=M))
    (algebraMap R (Subalgebra.center R ((Standard.C R M).A K)) t)
    (originalChosenNativeG51 (k:=K) (R:=R) (M:=M))

abbrev OriginalChosenGammaFractionWitness51 (t : R)
    (d : OriginalChosenGammaCycle51 (K:=K) (R:=R) (M:=M) t)
    (n : ℕ) (e : OriginalChosenNativeE51 (k:=K) (R:=R) (M:=M))
    (b : ((Standard.C R M).A K)) : Prop :=
  @actualGammaFractionWitness51
    (Subalgebra.center R ((Standard.C R M).A K))
    ((Standard.C R M).A K)
    (OriginalChosenNativeE51 (k:=K) (R:=R) (M:=M))
    (OriginalChosenNativeF51 (k:=K) (R:=R) (M:=M))
    (OriginalChosenNativeG51 (k:=K) (R:=R) (M:=M))
    inferInstance inferInstance inferInstance
    (originalChosenNativeEGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeEModule51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeFGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeFModule51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeGGroup51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeGModule51 (k:=K) (R:=R) (M:=M))
    (algebraMap R (Subalgebra.center R ((Standard.C R M).A K)) t)
    (originalChosenNativeJ51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeF51 (k:=K) (R:=R) (M:=M))
    (originalChosenNativeG51 (k:=K) (R:=R) (M:=M))
    d n e b

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 140000 in
def originalUnframedIntrinsicGammaMark51
    (x : COS.H (full ((Standard.C R M).data K)) (-1))
    (d : OriginalChosenGammaCycle51 (K:=K) (R:=R) (M:=M)
      (originalMCMParameterLift51 K h p (Depth.generator depth) small res).t)
    (n : ℕ) (e : OriginalChosenNativeE51 (k:=K) (R:=R) (M:=M))
    (b : ((Standard.C R M).A K))
    (hw : OriginalChosenGammaFractionWitness51 (K:=K) (R:=R) (M:=M)
      (originalMCMParameterLift51 K h p (Depth.generator depth) small res).t d n e b) :=
  let P := _root_.HigherReconstruction.FiniteQuotient.Standard.target K
    (originalMCMFreeLocus51 h p (Depth.generator depth) small) res
  let t := (originalMCMParameterLift51 K h p (Depth.generator depth) small res).t
  let s := originalChosenGammaGeometricS51 h p depth small res ar ld
  @originalIntrinsicOddGammaMarkedLaw51 K R M iK iR ikR iLocal iNoeth iM iRM iFin ikM itower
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
    x d n e b hw

#print axioms originalUnframedIntrinsicGammaMark51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
