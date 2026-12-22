import D5ActualSchemeStalkPointProductArrow
import D5ActualSchemeStalkPointProductRead
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! The actual neighborhood read and germ-coordinate construction
are inverse. The target remains the same already constructed
point-product module sheaf, with its literal scalar restrictions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualSchemeStalkPointProductArrow_read_inverse (M : X.Modules)
    (I : NativeActualSchemeStalkModuleFamily X) (h : NativeActualSchemeStalkPointArrowFamily M I) :
    (fun x => nativeActualSchemeStalkPointProductRead (nativeActualSchemeStalkPointProductArrow M I h) x) = h := by
  funext x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨V, hx, z, hz⟩ := TopCat.Presheaf.germ_exist M.val.presheaf x y
  calc
    _ = nativeActualSchemeStalkPointProductRead (nativeActualSchemeStalkPointProductArrow M I h) x
        (nativeActualSchemeAdditiveGerm M hx z) :=
      congrArg (fun t : nativeActualSchemeModuleStalk M x =>
        nativeActualSchemeStalkPointProductRead (nativeActualSchemeStalkPointProductArrow M I h) x t) hz.symm
    _ = h x (nativeActualSchemeAdditiveGerm M hx z) :=
      (nativeActualSchemeStalkPointProductRead_germ (nativeActualSchemeStalkPointProductArrow M I h) hx z).trans
        (nativeActualSchemeStalkPointProductArrow_read M I h V z ⟨x, hx⟩)
    _ = _ := congrArg (fun t : nativeActualSchemeModuleStalk M x => h x t) hz

theorem nativeActualSchemeStalkPointProductRead_arrow_inverse (M : X.Modules)
    (I : NativeActualSchemeStalkModuleFamily X) (f : M ⟶ nativeActualSchemeStalkPointProductSheaf I) :
    nativeActualSchemeStalkPointProductArrow M I (nativeActualSchemeStalkPointProductRead f) = f := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext x
  exact (nativeActualSchemeStalkPointProductArrow_read M I (nativeActualSchemeStalkPointProductRead f)
    V.unop z x).trans (nativeActualSchemeStalkPointProductRead_germ f x.property z)

def nativeActualSchemeStalkPointProductHomEquiv (M : X.Modules)
    (I : NativeActualSchemeStalkModuleFamily X) :
    (M ⟶ nativeActualSchemeStalkPointProductSheaf I) ≃ NativeActualSchemeStalkPointArrowFamily M I where
  toFun f := nativeActualSchemeStalkPointProductRead f
  invFun := nativeActualSchemeStalkPointProductArrow M I
  left_inv := nativeActualSchemeStalkPointProductRead_arrow_inverse M I
  right_inv := nativeActualSchemeStalkPointProductArrow_read_inverse M I

#print axioms nativeActualSchemeStalkPointProductArrow_read_inverse
#print axioms nativeActualSchemeStalkPointProductRead_arrow_inverse
#print axioms nativeActualSchemeStalkPointProductHomEquiv
end HigherReconstruction.D5ActualAffine
end
