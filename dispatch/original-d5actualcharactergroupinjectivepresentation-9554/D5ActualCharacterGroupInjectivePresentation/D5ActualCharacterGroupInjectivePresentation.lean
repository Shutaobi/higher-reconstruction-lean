import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Category.Grp.Injective

/-! Concrete injective presentation using the character detector
already available in the pinned Mathlib objects. This derives the
presentation from exact element evaluation and divisible-group
injectivity, without importing an unmounted EnoughInjectives object. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory
universe u

abbrev NativeActualCharacterGroupProduct (A : AddCommGrpCat.{u}) :=
  CharacterModule A → ULift.{u} (AddCircle (1 : ℚ))

def nativeActualCharacterGroupArrow (A : AddCommGrpCat.{u}) :
    A ⟶ AddCommGrpCat.of (NativeActualCharacterGroupProduct A) :=
  AddCommGrpCat.ofHom
    { toFun := fun a c => ULift.up (c a)
      map_zero' := by
        funext c
        exact congrArg ULift.up (map_zero c)
      map_add' := by
        intro a b
        funext c
        exact congrArg ULift.up (map_add c a b) }

theorem nativeActualCharacterGroupArrow_injective (A : AddCommGrpCat.{u}) :
    Function.Injective (nativeActualCharacterGroupArrow A) := by
  intro a b h
  apply sub_eq_zero.mp
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  have hc : c a = c b :=
    congrArg (fun w : NativeActualCharacterGroupProduct A => (w c).down) h
  exact (map_sub c a b).trans (sub_eq_zero.mpr hc)

def nativeActualCharacterGroupPresentation (A : AddCommGrpCat.{u}) :
    InjectivePresentation A where
  J := AddCommGrpCat.of (NativeActualCharacterGroupProduct A)
  injective := AddCommGrpCat.injective_of_divisible (NativeActualCharacterGroupProduct A)
  f := nativeActualCharacterGroupArrow A
  mono := ConcreteCategory.mono_of_injective _ (nativeActualCharacterGroupArrow_injective A)

theorem nativeActualCharacterGroupsEnoughInjectives : EnoughInjectives AddCommGrpCat.{u} :=
  ⟨fun A => ⟨nativeActualCharacterGroupPresentation A⟩⟩

#print axioms nativeActualCharacterGroupArrow
#print axioms nativeActualCharacterGroupArrow_injective
#print axioms nativeActualCharacterGroupPresentation
#print axioms nativeActualCharacterGroupsEnoughInjectives
end HigherReconstruction.D5ActualAffine
end
