import D5ActualSchemeModuleStalkAddMap
import D5ActualModuleMonoSectionInjectivity
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! A monomorphism of actual scheme modules induces an injective
map of their original additive stalks. Exact local section reflection
and actual filtered germs are used; not a flatness assumption. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {M N : X.Modules}

theorem nativeActualSchemeModuleStalkAddMap_injective (f : M ⟶ N) [Mono f] (x : X) :
    Function.Injective (nativeActualSchemeModuleStalkAddMap f x) :=
  TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
    (f := nativeActualSchemeModuleUnderlyingPresheafMap f)
    (fun V => nativeActualModuleMono_sectionInjective f (op V)) x

#print axioms nativeActualSchemeModuleStalkAddMap_injective
end HigherReconstruction.D5ActualAffine
end
