import HigherReconstruction.DiagonalBRTVActualFibreAnnihilatedModule31
import HigherReconstruction.DiagonalBRTVDescend

/-! The instance on the actual ε/F quotient is exactly the frozen
coefficient descent used for the original literal cokernels: both
actions are the very same chosen π-lift on the same P-module. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
universe u
variable {k I R M : Type u} [Field k] [CommRing R] [Algebra k R]
variable [AddCommGroup M] [Module (P k I) M]
variable {F : P k I} (s : Fibre k R F) (hF : ∀ x : M, F • x = 0)

theorem nativeFibreAnnihilatedModule_eq_descend31 :
    nativeFibreAnnihilatedModule31 s hF = s.descend hF := by
  apply Module.ext'
  intro r x
  rfl

#print axioms nativeFibreAnnihilatedModule_eq_descend31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
