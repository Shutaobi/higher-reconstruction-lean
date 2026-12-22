import HigherReconstruction.DiagonalBRTVOrdinaryPeriodicBoundExtTest31
import HigherReconstruction.DiagonalBRTVActualAmbientCartierBounds31

/-! The same original formal ambient P supplies the ordinary finite
ExtTest bound, including its own cyclic quotient modules. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
local notation "S" => P k I

theorem actualAmbientFiniteExtTest31 (a : Affine F) (M : Type u)
    [AddCommGroup M] [Module S M] [Module.Finite S M] :
    FiniteQuotient.ExtTest.Test k S (Fintype.card I) M := by
  letI : IsNoetherianRing S := a.regular.noetherian
  exact FiniteQuotient.actualExtTest_of_periodicBound31 k (Fintype.card I) M
    (brtvRegularAmbientFiniteBound31 a M)

theorem actualAmbientCyclicExtTest31 (a : Affine F) (U : Ideal S) :
    FiniteQuotient.ExtTest.Test k S (Fintype.card I) (S ⧸ U) := by
  letI : Module.Finite S (S ⧸ U) := Module.Finite.of_surjective U.mkQ U.mkQ_surjective
  exact actualAmbientFiniteExtTest31 a (S ⧸ U)

#print axioms actualAmbientFiniteExtTest31
#print axioms actualAmbientCyclicExtTest31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
