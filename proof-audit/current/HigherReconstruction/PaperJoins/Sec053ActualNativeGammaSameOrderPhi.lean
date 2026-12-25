import HigherReconstruction.PaperJoins.Sec053ActualNativeGammaSameOrderLift
import HigherReconstruction.PaperJoins.Sec052NativeGammaWordDirect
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

/-- All Hochschild cochain words of the actual original phi, on the same
native Γ classes, use precomposition with the inverse of its actual local
cohomology map. Specialized here to the NCCR's own charts. -/
def original53NativeGammaPhiEveryWord :=
  originalNativeGammaPhiEveryWordDirect52
    (original53LiteralNativeGammaLift A) (original53LiteralNativeGammaLift B) phi

#print axioms original53NativeGammaPhiEveryWord
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
