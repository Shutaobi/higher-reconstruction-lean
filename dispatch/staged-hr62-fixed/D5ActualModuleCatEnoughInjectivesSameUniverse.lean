import D5ActualCharacterGroupInjectivePresentation
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Enough injectives for modules over a ring in the same universe,
built from the verified character presentation and the actual
restriction/coextension adjunction along ℤ→R. This applies to each
literal scheme stalk ring, independently of the original sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory
universe u

theorem nativeActualModuleCatEnoughInjectivesSameUniverse (R : Type u) [Ring R] :
    EnoughInjectives (ModuleCat.{u} R) := by
  letI : EnoughInjectives AddCommGrpCat.{u} := nativeActualCharacterGroupsEnoughInjectives
  let F : ModuleCat.{u} ℤ ⥤ AddCommGrpCat.{u} := forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}
  letI : F.IsEquivalence := inferInstanceAs
    ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).IsEquivalence)
  letI : EnoughInjectives (ModuleCat.{u} ℤ) := EnoughInjectives.of_equivalence F
  exact EnoughInjectives.of_adjunction (ModuleCat.restrictCoextendScalarsAdj.{u} (algebraMap ℤ R))

#print axioms nativeActualModuleCatEnoughInjectivesSameUniverse
end HigherReconstruction.D5ActualAffine
end
