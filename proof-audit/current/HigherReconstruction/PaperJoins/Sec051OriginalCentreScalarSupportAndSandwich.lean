import HigherReconstruction.PaperJoins.Sec051OriginalStableMarkLiteralH0CentreSupport
import HigherReconstruction.PaperJoins.Sec051ActualMCMOddOnLiteralH0Dual

/- Uncompiled. The published radical donor already proves the entire
support-ideal equality on the original coefficient. Expose exactly its
centre-module structure, finite/noetherian facts and the actual linear
sandwich action for the native local-cohomology consumer. No new support
hypothesis and no quotient or arbitrary centre is chosen. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open FiniteQuotient FiniteQuotient.Standard
universe u
section Centre
variable (R A : Type u) [CommRing R] [Ring A] [Algebra R A]

/-- Exactly the centre inclusion used in unreducedCentreRadical51. -/
def originalCentreAlgebra51 : Algebra (Subalgebra.center R A) A :=
  (Subalgebra.center R A).val.toRingHom.toAlgebra' (fun z a =>
    ((Subalgebra.mem_center_iff.mp z.property) a).symm)
attribute [local instance] originalCentreAlgebra51

def originalCentreScalarTower51 : IsScalarTower R (Subalgebra.center R A) A :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
attribute [local instance] originalCentreScalarTower51

theorem originalCentreFiniteOverBase51 [IsNoetherianRing R] [Module.Finite R A] :
    Module.Finite R (Subalgebra.center R A) :=
  Module.Finite.of_injective (Subalgebra.center R A).val.toLinearMap Subtype.val_injective

theorem originalCentreNoetherian51 [IsNoetherianRing R] [Module.Finite R A] :
    IsNoetherianRing (Subalgebra.center R A) := by
  letI : Module.Finite R (Subalgebra.center R A) := originalCentreFiniteOverBase51 R A
  exact IsNoetherianRing.of_finite R (Subalgebra.center R A)

theorem originalModuleFiniteOverItsCentre51 [Module.Finite R A] :
    Module.Finite (Subalgebra.center R A) A :=
  Module.Finite.of_restrictScalars_finite R (Subalgebra.center R A) A

/-- The specified geometric support extension: extension of the principal
ideal (t) along the actual R→Z, not contraction from A. -/
theorem originalCentrePrincipalIsExtension51 (t : R) :
    Ideal.map (algebraMap R (Subalgebra.center R A)) (Ideal.span ({t} : Set R)) =
      centrePrincipal51 R A t := by
  rw [Ideal.map_span,Set.image_singleton]

/-- Actual A-bimodule action on the original module A; this is Z-linear. -/
def originalCentralSandwichLinear51 (a b : A) :
    A →ₗ[Subalgebra.center R A] A where
  toFun x := b * (x * a)
  map_add' x y := by simp only [add_mul,mul_add]
  map_smul' z x := by
    change b * (((z : A) * x) * a) = (z : A) * (b * (x * a))
    have hz : b * (z : A) = (z : A) * b :=
      (Subalgebra.mem_center_iff.mp z.property) b
    calc
      _ = (b * (z : A)) * (x*a) := by simp only [mul_assoc]
      _ = ((z : A) * b) * (x*a) := congrArg (fun c => c*(x*a)) hz
      _ = _ := mul_assoc _ _ _

theorem originalCentreSandwichRestrictsToActualR51 (a b : A) :
    (originalCentralSandwichLinear51 R A a b).restrictScalars R =
      (LinearMap.mulLeft R b).comp (LinearMap.mulRight R a) := by
  ext x
  rfl

end Centre

section Literal
variable (k R M : Type u) [Field k] [CommRing R] [Algebra k R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module k M] [IsScalarTower k R M]
attribute [local instance] Standard.stable_finite

/-- Finite over the actual H0 base, from the published R-algebra equivalence. -/
theorem originalLiteralH0IsFiniteOverBase51 : Module.Finite R ((Standard.C R M).A k) :=
  Module.Finite.equiv (Standard.actualBase (T:=R) (M:=M) k).toLinearEquiv

/-- The true unreduced centre of the actual H0 algebra is noetherian. -/
theorem originalLiteralH0CentreIsNoetherian51 :
    IsNoetherianRing (Subalgebra.center R ((Standard.C R M).A k)) := by
  letI : Module.Finite R ((Standard.C R M).A k) := originalLiteralH0IsFiniteOverBase51 k R M
  exact originalCentreNoetherian51 R ((Standard.C R M).A k)

end Literal

#print axioms originalLiteralH0CentreIsNoetherian51
#print axioms originalCentrePrincipalIsExtension51
#print axioms originalCentreSandwichRestrictsToActualR51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
