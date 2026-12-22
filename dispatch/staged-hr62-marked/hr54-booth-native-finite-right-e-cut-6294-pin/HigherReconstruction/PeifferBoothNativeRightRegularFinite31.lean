import HigherReconstruction.PeifferExactCorner

/-! The literal right ring is finite over the same commutative base.
Opposite multiplication does not alter this scalar module. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
open MulOpposite
universe u

variable (T G : Type u) [CommRing T] [AddCommGroup G] [Module T G]

def nativeRightEndOppEquiv31 : Module.End T G ≃ₗ[T] (Module.End T G)ᵐᵒᵖ where
  toFun := op
  invFun := unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem nativeRightEndOpp_finite31 [IsNoetherianRing T] [Module.Finite T G] :
    Module.Finite T (Module.End T G)ᵐᵒᵖ := by
  letI : Module.Finite T (Module.End T G) := inferInstance
  exact Module.Finite.equiv (nativeRightEndOppEquiv31 T G)

#print axioms nativeRightEndOppEquiv31
#print axioms nativeRightEndOpp_finite31
end HigherReconstruction.FiniteQuotient.Corner
