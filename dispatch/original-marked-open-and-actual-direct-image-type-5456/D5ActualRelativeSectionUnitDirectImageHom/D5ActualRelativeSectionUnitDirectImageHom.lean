import D5ActualModuleDirectImage
import D5ActualRelativeSectionUnitPostcompose

/-! The actual semilinear section unit is precisely the adjunction
arrow from the fixed old sheaf to the true direct image of the
given new sheaf. This checks that the universal-unit input has the
ordinary sheaf-morphism type. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {T : X.Modules} {M : Y.Modules}

def toDirectImageHom (η : NativeActualRelativeSectionUnit g T M) :
    T ⟶ nativeActualModuleDirectImage g M := by
  refine ⟨PresheafOfModules.homMk η.nat ?_⟩
  intro W r x
  exact η.smul_app W.unop r x

def fromDirectImageHom (h : T ⟶ nativeActualModuleDirectImage g M) :
    NativeActualRelativeSectionUnit g T M where
  nat := (PresheafOfModules.toPresheaf _).map h.val
  smul_app W r x := by
    let a := (h.val.app (op W)).hom
    let z : chartSections (g ⁻¹ᵁ W) M := a x
    change (show chartSections (g ⁻¹ᵁ W) M from a (r • x)) = ((g.app W).hom r) • z
    exact a.map_smul r x

def actualDirectImageHomEquiv :
    NativeActualRelativeSectionUnit g T M ≃ (T ⟶ nativeActualModuleDirectImage g M) where
  toFun := toDirectImageHom
  invFun := fromDirectImageHom
  left_inv η := by
    apply eq_of_nat
    ext W x
    rfl
  right_inv h := by
    apply SheafOfModules.hom_ext
    ext W x
    rfl

theorem actualDirectImageHomEquiv_reads (η : NativeActualRelativeSectionUnit g T M)
    (W : X.Opens) (x : chartSections W T) :
    ((actualDirectImageHomEquiv η).val.app (op W)).hom x = η.nat.app (op W) x :=
  rfl

#print axioms toDirectImageHom
#print axioms actualDirectImageHomEquiv
#print axioms actualDirectImageHomEquiv_reads
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
