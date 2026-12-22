import HigherReconstruction.IRGenerator
import HigherReconstruction.IQZero
import HigherReconstruction.IJActive

/-!
# A zero ordinary quotient forces M=0 and precludes the NCCR hypothesis itself
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)



open ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

namespace Generator
variable (D : Generator k R M)

def asOrder (h : ThirdProjective (Γ)ᵐᵒᵖ) : Order k R M where
  S := D.S
  sys := D.sys
  eqn := D.eqn
  normal := D.normal
  dim := D.dim
  res := D.res
  singular := D.singular
  small := D.small
  depth := D.depth
  third := h

variable [Module.Finite R M] [Module k M] [IsScalarTower k R M]

include D in
theorem cannot (h : Subsingleton ((C R M).A k)) : ¬ ThirdProjective (Γ)ᵐᵒᵖ := by
  intro t
  letI := (D.asOrder t).active
  exact one_ne_zero (h.elim 1 0)


include D in
theorem exhaust (h : Subsingleton ((C R M).A k)) :
    Subsingleton M ∧ ¬ ThirdProjective (Γ)ᵐᵒᵖ ∧ Nonempty (R ≃ₐ[k] Γ) :=
  ⟨(Standard.zero_iff k D.noFree).mp h,D.cannot h,⟨Standard.endEquiv k D.noFree⟩⟩

#print axioms asOrder
#print axioms cannot
#print axioms exhaust
end Generator

end HigherReconstruction.PeifferBar.Adjoined.Modifying

