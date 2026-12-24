import HigherReconstruction.PaperJoins.Sec051OriginalPrescribedStableCofinalDonor
import HigherReconstruction.PaperJoins.Sec051GenericLiteralCentreCofinalFromStableMap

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



-- These are the actual centre isomorphism and actual semilinear numerator,
-- not new chosen equivalences. Their abstract definitions preserve the
-- literal underlying original phi.
set_option maxRecDepth 6500 in
def originalLiteralCentrePhi53 :=
  actualCentrePhiFromAlgebraEquiv51 R S phi

set_option maxRecDepth 6500 in
def originalLiteralCentrePhiNumerator53 :=
  actualCentrePhiNumeratorFromAlgebraEquiv51 R S phi

-- Discharge the actual cofinal centre equation and all layer reads on
-- precisely the q already printed in originalLiteralH0PhiEveryWord53.
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
set_option profiler true in
def originalLiteralCechPhiCofinalCenterData53 :=
  literalCentreCofinalFromStableMap51
    (k:=k) (R:=R) (S:=S) (U:=Stable R M) (V:=Stable S N)
    (A:=((Standard.C R M).A k)) (B:=((Standard.C S N).A k))
    l.t r.t (Standard.actual (T:=R) (M:=M) k) (Standard.actual (T:=S) (M:=N) k) phi
    (originalStableToH0Cech51 (R:=R) (M:=M) k l.t)
    (originalStableToH0Cech51 (R:=S) (M:=N) k r.t)
    (originalUnreducedThetaLoc53 F G
      (((Standard.actual (T:=R) (M:=M) k).trans phi).trans (Standard.actual (T:=S) (M:=N) k).symm) l r)
    (originalStableToH0Cech_layer51 (R:=R) (M:=M) k l.t)
    (originalStableToH0Cech_layer51 (R:=S) (M:=N) k r.t)
    (Standard.actualBase (T:=R) (M:=M) k).commutes
    (Standard.actualBase (T:=S) (M:=N) k).commutes
    (originalLiteralPhiStableCofinal51 F G l r phi sA sB)

-- Same literal q and actual original sandwich. Inference avoids the
-- failed repeated concrete existential eliminator of 1248.
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
def originalLiteralCechPhiSandwich51 :=
  literalCentreSandwichFromCofinalMap51
    (k:=k) l.t r.t phi (originalLiteralCechPhi51 F G l r phi)
    (originalLiteralCechPhiCofinalCenterData53 F G l r phi sA sB)

#print axioms originalLiteralCentrePhiNumerator53
#print axioms originalLiteralCechPhiCofinalCenterData53
#print axioms originalLiteralCechPhiSandwich51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
