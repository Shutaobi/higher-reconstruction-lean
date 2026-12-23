import HigherReconstruction.PaperJoins.Sec051OriginalChosenMCMFrameWithZero
import HigherReconstruction.PaperJoins.Sec051OriginalMCMCoefficientProposition
import HigherReconstruction.PaperJoins.Sec051ActualMCMOddOnLiteralH0Dual
import HigherReconstruction.PaperJoins.Sec051GenericLiteralCechRecordTransport
import HigherReconstruction.PaperJoins.Sec051OriginalMCMIdentityCechTarget

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport
attribute [local instance] cechKModule51
universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M]
    [IsScalarTower k R M] {P : Pack k ((Standard.C R M).A k)} {t : R}

set_option maxRecDepth 6500 in
/-- Same Proposition 5.1 record on the literal ordinary quotient. The only
supplied item is its already constructed geometric MCM record. -/
def originalMCMLiteralH0Proposition51 (s : OriginalMCMCoefficientStatement51 k R M P t) :
    originalMCMLiteralCechTarget51 (k:=k) (R:=R) (M:=M) P t := by
  let W := (Standard.C R M).data k
  let β : Stable R M ≃ₐ[k] (Standard.C R M).A k := Standard.actual (T:=R) (M:=M) k
  let J : originalCechOmega51 k R (Stable R M) t ≃ₗ[k]
      originalCechOmega51 k R ((Standard.C R M).A k) t := originalStableToH0Dual51 (R:=R) (M:=M) k t
  exact literalIdentityCechTransport51 (k:=k) (R:=R) (B:=Stable R M)
    (Λ:=Module.End R (R × M)) (D:=Clean R ((Standard.C R M).A k))
    W (ρ:=inferInstanceAs (Algebra R ((Standard.C R M).A k))) P β t s J
    (originalLiteralH0SupportOfOdd51 s)
    (fun z n y => originalLiteralH0Dual_mark51 s ((fullHminus W).toLinearMap z) n y)
    (fun a b v => originalStableToH0Dual_both51 (R:=R) (M:=M) k t a b v)

#print axioms originalMCMLiteralH0Proposition51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end

-- Suffix, after the namespace/section end in the file declaring originalMCMLiteralH0Proposition51.
-- At the head of that file, add the two verified imports:
-- import HigherReconstruction.PaperJoins.Sec051OriginalChosenMCMFrameWithZero
-- import HigherReconstruction.PaperJoins.Sec051OriginalMCMCoefficientProposition
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport CechSupport.Lift.OriginalReductionPC
attribute [local instance] Standard.stable_finite Series.isLocal Series.isNoetherian cechKModule51
universe u
variable {K S R M : Type u} [Field K]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [Algebra S R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module S M] [IsScalarTower S R M]
    [Algebra K S] [Algebra K R] [Module K M] [IsScalarTower K S R]
    [IsScalarTower K S M] [IsScalarTower K R M] [IsAdicComplete (maximalIdeal R) R]
    (h : Hyp S R) (p : Depth.Parameters S 4) (depth : Depth.AtLeast R (Module.End R (R × M)) 3)
    (small : DimensionAtMostOne (singularPrimes R))
    (res : Function.Surjective (algebraMap K (R ⧸ maximalIdeal R)))

/-- Proposition 5.1 on the literal unreduced H⁰ quotient, for the one chosen
frame of the given M only. The reference Čech model is not a new definition
of the categorical local-cohomology functor. -/
def originalUnframedLiteralH0Proposition51
    (ar : Nontrivial ((Standard.C R M).A K) →
      ((originalChosenMCMFrame51 (M:=M) h p depth).2.2.2).AR
        (AlgEquiv.refl : Stable R M ≃ₐ[K] Stable R M)
        (Standard.source K (originalMCMFreeLocus51 h p (Depth.generator depth) small) res).chart)
    (ld : Nontrivial ((Standard.C R M).A K) →
      (originalMCMParameterLift51 K h p (Depth.generator depth) small res).Stacks
        (Matlis.Hull.build res)) :
    let L := originalMCMFreeLocus51 h p (Depth.generator depth) small
    let P := _root_.HigherReconstruction.FiniteQuotient.Standard.target K L res
    let l := originalMCMParameterLift51 K h p (Depth.generator depth) small res
    originalMCMLiteralCechTarget51 (k:=K) (R:=R) (M:=M) P l.t :=
  originalMCMLiteralH0Proposition51 (k:=K) (R:=R) (M:=M)
    (originalMCMCoefficientProposition51 h p depth small res
      (originalChosenMCMFrame51 (M:=M) h p depth).2.2.2 ar ld)

#print axioms originalUnframedLiteralH0Proposition51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
