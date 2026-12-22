import D5ActualSchemeStalkPointProductArrow
import D5ActualSchemeStalkPointProductRead
import D5ActualSchemeModuleStalkAddMapMono
import D5ActualSchemeModuleStalkLinearMap
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! The point product of injective actual stalk modules is
categorically injective in the same X.Modules. Extend on genuine
stalks, then use the exact germ and coordinate reads to check
the factorization on every original section. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualSchemeModuleStalkMap_mono {A B : X.Modules}
    (f : A ⟶ B) [Mono f] (x : X) : Mono (nativeActualSchemeModuleStalkMap f x) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  exact nativeActualSchemeModuleStalkAddMap_injective f x

theorem nativeActualSchemeStalkPointProductSheaf_injective
    (I : NativeActualSchemeStalkModuleFamily X) (hI : ∀ x : X, Injective (I x)) :
    Injective (nativeActualSchemeStalkPointProductSheaf I) := by
  constructor
  intro A B g f hf
  letI : Mono f := hf
  let k : NativeActualSchemeStalkPointArrowFamily B I := fun x => by
    letI : Injective (I x) := hI x
    letI : Mono (nativeActualSchemeModuleStalkMap f x) := nativeActualSchemeModuleStalkMap_mono f x
    exact Injective.factorThru (nativeActualSchemeStalkPointProductRead g x)
      (nativeActualSchemeModuleStalkMap f x)
  have hk (x : X) : nativeActualSchemeModuleStalkMap f x ≫ k x =
      nativeActualSchemeStalkPointProductRead g x := by
    letI : Injective (I x) := hI x
    letI : Mono (nativeActualSchemeModuleStalkMap f x) := nativeActualSchemeModuleStalkMap_mono f x
    exact Injective.comp_factorThru (nativeActualSchemeStalkPointProductRead g x)
      (nativeActualSchemeModuleStalkMap f x)
  refine ⟨nativeActualSchemeStalkPointProductArrow B I k, ?_⟩
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext x
  let a := nativeActualSchemeAdditiveGerm A x.property z
  calc
    _ = k x.val (nativeActualSchemeAdditiveGerm B x.property (f.val.app V z)) :=
      nativeActualSchemeStalkPointProductArrow_read B I k V.unop (f.val.app V z) x
    _ = k x.val (nativeActualSchemeModuleStalkMap f x.val a) :=
      congrArg (fun w : nativeActualSchemeModuleStalk B x.val => k x.val w)
        (nativeActualSchemeModuleStalkMap_germ f x.property z).symm
    _ = nativeActualSchemeStalkPointProductRead g x.val a :=
      congrArg (fun s : nativeActualSchemeModuleStalk A x.val ⟶ I x.val => s a) (hk x.val)
    _ = _ := nativeActualSchemeStalkPointProductRead_germ g x.property z

#print axioms nativeActualSchemeModuleStalkMap_mono
#print axioms nativeActualSchemeStalkPointProductSheaf_injective
end HigherReconstruction.D5ActualAffine
end
