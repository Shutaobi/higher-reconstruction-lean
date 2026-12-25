import HigherReconstruction.PaperJoins.Sec051OriginalMCMCoefficientProposition
import HigherReconstruction.ITOrbit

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
variable {k R M S N : Type u} [Field k]
  [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [CommRing S] [Algebra k S] [IsLocalRing S] [IsNoetherianRing S]
  [AddCommGroup N] [Module S N] [Module.Finite S N] [Module k N] [IsScalarTower k S N]

/- The first-window criterion at the exact two original finite MCM
coefficient records of Proposition 5.1, including the zero side.
No NCCR, global-dimension, higher-extension, or full dg equivalence
assumption is used. The chart's intrinsic action is the one with the
fixed ordinary marking; its full unreduced Cech dual realization is in
the coefficient records, not a replacement chosen by this lemma. -/
omit [IsNoetherianRing R] [Module.Finite R M] [IsNoetherianRing S] [Module.Finite S N] in
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6200 in
set_option synthInstance.maxHeartbeats 65000 in
theorem originalFirstSectionsAtOwnMCMCoefficients52
    (P : Pack k ((Standard.C R M).A k))
    (Q : Pack k ((Standard.C S N).A k))
    (t : R) (v : S)
    (a : OriginalMCMCoefficientStatement51 k R M P t)
    (b : OriginalMCMCoefficientStatement51 k S N Q v)
    (phi : ((Standard.C R M).A k) ≃ₐ[k] ((Standard.C S N).A k)) :
    windowOver ((Standard.C R M).data k) ((Standard.C S N).data k) phi ↔
      (P.chart.intrinsic Q.chart phi).change.transportEquiv ''
        a.geometric.line = b.geometric.line := by
  let a₀ : Represents ((Standard.C R M).data k) P := a.geometric
  let b₀ : Represents ((Standard.C S N).data k) Q := b.geometric
  change windowOver ((Standard.C R M).data k) ((Standard.C S N).data k) phi ↔
    (P.chart.intrinsic Q.chart phi).change.transportEquiv '' a₀.line = b₀.line
  exact a₀.first b₀ phi

#print axioms originalFirstSectionsAtOwnMCMCoefficients52

end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
