import D5ActualSchemeStalkPointProductInjective
import D5ActualSchemeStalkPointProductArrowMono
import D5ActualModuleCatEnoughInjectivesSameUniverse

/-! Explicit injective presentation of the same scheme module.
Use an injective presentation over each literal Oₓ, form the true
point-product sheaf, and map by the actual germs. No Noetherian,
affine, old-split, or cohomological vanishing premise is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}}

def nativeActualSchemeModuleStalkPresentation (M : X.Modules) (x : X) :
    InjectivePresentation (nativeActualSchemeModuleStalk M x) := by
  letI : EnoughInjectives (ModuleCat.{u} (X.presheaf.stalk x)) :=
    nativeActualModuleCatEnoughInjectivesSameUniverse (X.presheaf.stalk x)
  exact Classical.choice (EnoughInjectives.presentation (nativeActualSchemeModuleStalk M x))

def nativeActualSchemeModuleInjectivePresentation (M : X.Modules) : InjectivePresentation M := by
  let p := nativeActualSchemeModuleStalkPresentation M
  let I : NativeActualSchemeStalkModuleFamily X := fun x => (p x).J
  let i : NativeActualSchemeStalkPointArrowFamily M I := fun x => (p x).f
  have hinj (x : X) : Function.Injective (i x) :=
    (ModuleCat.mono_iff_injective (p x).f).mp (p x).mono
  exact
    { J := nativeActualSchemeStalkPointProductSheaf I
      injective := nativeActualSchemeStalkPointProductSheaf_injective I (fun x => (p x).injective)
      f := nativeActualSchemeStalkPointProductArrow M I i
      mono := nativeActualSchemeStalkPointProductArrow_mono M I i hinj }

theorem nativeActualSchemeModulesEnoughInjectives (X : Scheme.{u}) : EnoughInjectives X.Modules :=
  ⟨fun M => ⟨nativeActualSchemeModuleInjectivePresentation M⟩⟩

#print axioms nativeActualSchemeModuleStalkPresentation
#print axioms nativeActualSchemeModuleInjectivePresentation
#print axioms nativeActualSchemeModulesEnoughInjectives
end HigherReconstruction.D5ActualAffine
end
