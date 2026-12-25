import HigherReconstruction.PaperJoins.Sec053ActualNativeGammaSameOrderLift
import HigherReconstruction.PaperJoins.Sec052NativeGammaHHMarkDirect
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

/-- HH³ on the full algebraic dual of the native center injective-prefix
torsion H¹, with the actual marked coefficient equivalence. -/
def original53LiteralNativeGammaHH :=
  originalNativeGammaHHMarkDirect52 (original53LiteralNativeGammaLift A)

#print axioms original53LiteralNativeGammaHH
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
