import HigherReconstruction.NBScalar
import HigherReconstruction.KEColumn

/-!
# Booth §6.3 on the actual endomorphism ring

Λ acts on Λe by left multiplication.  On the other side the action
through eΛe is the scalar R action.  Both identities are in the actual
endomorphism ring; in particular the opposite convention used to encode
right modules has not changed which side is Noetherian.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.FreeComponent
open FiniteQuotient FiniteQuotient.Standard
open PCTensor.Words (scalar scalar_val scalar_mul right_scalar)
universe u
set_option maxHeartbeats 1350000
set_option maxRecDepth 10500
variable (k R M : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

theorem right_noetherian [IsNoetherianRing R] [Module.Finite R M] :
    IsNoetherianRing (Module.End R (R × M))ᵐᵒᵖ := by
  letI : Module.Finite R (Module.End R (R × M)) := inferInstance
  exact IsNoetherianRing.of_finite R (Module.End R (R × M))ᵐᵒᵖ

theorem exact_corner :
    Function.Bijective (scalar R ((C R M).data k)) ∧
    (scalar R ((C R M).data k) 1).val = (C R M).e ∧
    ∀ x y : R, (scalar R ((C R M).data k) (x*y)).val =
      (scalar R ((C R M).data k) x).val * (scalar R ((C R M).data k) y).val := by
  refine ⟨Recognition.scalar_bijective k (C R M),?_,scalar_mul R _⟩
  exact (scalar_val R ((C R M).data k) 1).trans (one_smul R (C R M).e)

theorem column_right (z : Column R M) (x : R) :
    z.val.unop * (scalar R ((C R M).data k) x).val = x • z.val.unop := by
  have fixed : z.val.unop * (C R M).e = z.val.unop :=
    congrArg MulOpposite.unop (((C R M).cut_mem _).mp z.property)
  rw [scalar_val,mul_smul_comm]
  exact congrArg (x • ·) fixed

theorem column_left (z : Column R M) (a : Module.End R (R × M)) :
    ((evaluation R M).symm (a (evaluation R M z))).val.unop = a * z.val.unop :=
  ExactImage.regularAction_unop a z

end HigherReconstruction.PeifferBar.Adjoined.FreeComponent
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.right_noetherian
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.exact_corner
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.column_right
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.column_left
