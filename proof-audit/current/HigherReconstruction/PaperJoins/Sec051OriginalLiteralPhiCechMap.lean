import HigherReconstruction.PaperJoins.Sec051OriginalCentreScalarSupportAndSandwich
import HigherReconstruction.PaperJoins.Sec053UnreducedThetaDenominatorAndDual
import HigherReconstruction.PaperJoins.Sec053LiteralH0EveryWordAndUnreducedDual

/- The same original prescribed H0 map and the same q as the verified
originalLiteralH0PhiEveryWord53. Only the previously established support
facts on the original stable centres feed the real cofinal denominator. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open ResidueDual ResidueDual.Series D5Contact.Formal.Geometry IsLocalRing
open CechSupport CechSupport.Lift.OriginalReductionPC
universe u
variable {k R S M N D E : Type u} [Field k]
    [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [CommRing S] [Algebra k S] [IsLocalRing S] [IsNoetherianRing S]
    [AddCommGroup N] [Module S N] [Module.Finite S N] [Module k N] [IsScalarTower k S N]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    [Ring E] [Algebra k E] [Algebra (O k) E] [IsScalarTower k (O k) E] [IsLocalRing (O k)]
    (F : Parameter k (Stable R M) D) (G : Parameter k (Stable S N) E)
    (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) F)
    (r : Lift (AlgEquiv.refl : Stable S N ≃ₐ[k] Stable S N) G)
    (phi : (Standard.C R M).A k ≃ₐ[k] (Standard.C S N).A k)
    {P : Pack k ((Standard.C R M).A k)} {Q : Pack k ((Standard.C S N).A k)}
    (sA : OriginalMCMCoefficientStatement51 k R M P l.t)
    (sB : OriginalMCMCoefficientStatement51 k S N Q r.t)
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] cechKModule51

-- This is q as used for the actual Hochschild words and coefficient vectors.
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
def originalLiteralCechPhi51 :
    Loc.H l.t ((Standard.C R M).A k) ≃ₗ[k] Loc.H r.t ((Standard.C S N).A k) :=
  let a := originalStableToH0Cech51 (R:=R) (M:=M) k l.t
  let b := originalStableToH0Cech51 (R:=S) (M:=N) k r.t
  let theta := ((Standard.actual (T:=R) (M:=M) k).trans phi).trans (Standard.actual (T:=S) (M:=N) k).symm
  (a.symm.trans (originalUnreducedThetaLoc53 F G theta l r)).trans b

#print axioms originalLiteralCechPhi51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
