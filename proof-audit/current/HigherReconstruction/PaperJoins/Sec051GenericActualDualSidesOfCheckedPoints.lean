import HigherReconstruction.PaperJoins.Sec051GenericActualCoefficientReadTransport
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open CechSupport
attribute [local instance] cechKModule51
universe u
variable {k R A B X : Type u} [Field k] [CommRing R] [Algebra k R]
    [Ring A] [Algebra k A] [Ring B] [Algebra R B] [Algebra k B]
    [AddCommGroup X] [Module k X] (t : R) (β : B ≃ₐ[k] A)
    (J : originalCechOmega51 k R B t ≃ₗ[k] (X →ₗ[k] k))
    (act : A → A → Module.End k (X →ₗ[k] k))

-- Extensionality of full algebraic dual maps is used at these generic
-- types, not at the original high-dimensional dg model.
theorem cechToActualDualSidesOfSandwichEval51
    (h : ∀ (a b : A) (w : originalCechOmega51 k R B t) (z : X),
      J (cechDualAct51 k R B t ((LinearMap.mulLeft R (β.symm b)).comp
        (LinearMap.mulRight R (β.symm a))) w) z = act a b (J w) z) :
    CechToActualDualSides51 t β J (fun a => act a 1) (fun b => act 1 b) :=
  cechToActualDualSidesOfSandwich51 t β J act (fun a b w => LinearMap.ext (h a b w))

#print axioms cechToActualDualSidesOfSandwichEval51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
