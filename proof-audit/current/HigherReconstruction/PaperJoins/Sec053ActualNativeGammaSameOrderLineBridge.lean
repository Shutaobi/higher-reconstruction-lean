import HigherReconstruction.PaperJoins.Sec053ActualNativeGammaSameOrderHH
import HigherReconstruction.PaperJoins.Sec053ActualNativeGammaSameOrderPhi
import HigherReconstruction.PaperJoins.Sec053ActualSameOrderHHTwoReadsPacked
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry ResidueDual
open CechSupport CechSupport.Lift.OriginalReductionPC CentreAtMCM
open FiniteQuotient.Recognition.Periodic IsLocalRing ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite cechKModule51
universe u
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module k M] [IsScalarTower k R M] [IsAdicComplete (maximalIdeal R) R]
    (A : Order k R M)

variable {S N : Type u} [CommRing S] [Algebra k S]
    [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [AddCommGroup N] [Module S N] [Module.Finite S N]
    [Module k N] [IsScalarTower k S N] [IsAdicComplete (maximalIdeal S) S]
    (B : Order k S N)
variable (phi : (C R M).A k ≃ₐ[k] (C S N).A k)

/-- Equality of the two marked image sets in the existing literal full Čech
dual iff equality of the corresponding image sets in the same intrinsic
native dual, for any original lines. Both squares use the identical phi
and the identical stable/ordinary marks. -/
def original53NativeGammaLineConditionIff
    (X : Set (FixedPhi.Ordinary.HH A.pack.chart.actions 3))
    (Y : Set (FixedPhi.Ordinary.HH B.pack.chart.actions 3)) :=
  let L := original53SameOrderHHTwoReads A
  let Rr := original53SameOrderHHTwoReads B
  let F := A.pack.chart
  let G := B.pack.chart
  let a := actual (T:=R) (M:=M) k
  let b := actual (T:=S) (M:=N) k
  ActualHHMarkedTwoReads53.changeCondition L Rr
    ((F.reindex a).phiStar (G.reindex b) phi 3) X Y

#print axioms original53NativeGammaLineConditionIff
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
