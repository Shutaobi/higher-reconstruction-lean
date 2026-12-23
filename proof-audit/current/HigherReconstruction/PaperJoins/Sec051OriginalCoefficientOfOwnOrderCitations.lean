import HigherReconstruction.PaperJoins.Sec051OriginalMCMCoefficientProposition
import HigherReconstruction.PaperJoins.Sec051SameMarkedReducedDenominatorsAndSeed
import HigherReconstruction.JXOrder

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open CentreAtMCM
attribute [local instance] Standard.stable_finite Series.isLocal Series.isNoetherian
universe u

namespace Order
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] [Algebra k A.S] [Module A.S M]
    [IsScalarTower k A.S R] [IsScalarTower A.S R M] [IsScalarTower k A.S M]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1500000 in
/-- Apply Proposition 5.1 on the given order's own frame. Its geometric component
represents the literal full dg algebra with the standard target marking. -/
def originalCoefficientOfOwnOrderCitations51
    (aAR : A.ARAt A.model) (aLD : A.stacksAt) :
    OriginalMCMCoefficientStatement51 k R M
      (_root_.HigherReconstruction.FiniteQuotient.Standard.target k A.locus.generator A.res)
      (originalMCMParameterLift51 k A.eqn A.sys A.mcm A.small A.res).t := by
  let l : CechSupport.Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) A.pack.chart :=
    originalMCMParameterLift51 k A.eqn A.sys A.mcm A.small A.res
  have sl : l.Stacks (Matlis.Hull.build A.res) :=
    CechSupport.Lift.sameMarkedStacks51 A.supporting l A.res A.hull aLD
  exact originalMCMCoefficientProposition51 A.eqn A.sys A.depth A.small A.res
    A.model.U (fun _ => aAR) (fun _ => sl)

#print axioms originalCoefficientOfOwnOrderCitations51
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end