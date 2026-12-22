import D5ActualSchemeStalkPointProductArrow
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! A faithful family of stalk reads gives a genuine monomorphism
into the same point-product module. Detection is by actual sheaf
germs on the unchanged underlying presheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualSchemeStalkPointProductArrow_sections_injective (M : X.Modules)
    (I : NativeActualSchemeStalkModuleFamily X) (h : NativeActualSchemeStalkPointArrowFamily M I)
    (hh : ∀ x : X, Function.Injective (h x)) (V : X.Opens) :
    Function.Injective (fun z : chartSections V M =>
      (nativeActualSchemeStalkPointProductArrow M I h).val.app (op V) z) := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨M.val.presheaf, M.isSheaf⟩
  intro z w he
  apply TopCat.Presheaf.section_ext F V z w
  intro x hx
  apply hh x
  have hz := nativeActualSchemeStalkPointProductArrow_read M I h V z ⟨x, hx⟩
  have hw := nativeActualSchemeStalkPointProductArrow_read M I h V w ⟨x, hx⟩
  have hzw := congrArg
    (fun t : NativeActualSchemePointProductSections (nativeActualSchemeStalkPointGroups I) V =>
      t ⟨x, hx⟩) he
  exact hz.symm.trans (hzw.trans hw)

theorem nativeActualSchemeStalkPointProductArrow_mono (M : X.Modules)
    (I : NativeActualSchemeStalkModuleFamily X) (h : NativeActualSchemeStalkPointArrowFamily M I)
    (hh : ∀ x : X, Function.Injective (h x)) :
    Mono (nativeActualSchemeStalkPointProductArrow M I h) := by
  constructor
  intro Z f g e
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply nativeActualSchemeStalkPointProductArrow_sections_injective M I h hh V.unop
  exact congrArg (fun k : Z ⟶ nativeActualSchemeStalkPointProductSheaf I => k.val.app V z) e

#print axioms nativeActualSchemeStalkPointProductArrow_sections_injective
#print axioms nativeActualSchemeStalkPointProductArrow_mono
end HigherReconstruction.D5ActualAffine
end
