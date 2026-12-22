import HigherReconstruction.HR67SameFFiniteStructureCechAugmentedShort
import HigherReconstruction.HR67SameFFiniteStructureCechBaseSheafAugmentation

/-! Compare the beginning of the actual original Čech resolution after
ordinary direct image with the same augmented row over the base. The
comparison on the marked initial term is the literal structure unit;
the two later maps are identities on the very same direct images.
No acyclicity or identification with a right-derived functor is used. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

def nativeSameFFiniteStructureCechBaseAugmentedShort
    (f : X ⟶ Spec R) : ShortComplex (Spec R).Modules :=
  ShortComplex.mk (nativeSameFFiniteStructureCechBaseSheafAugmentation f)
    ((nativeSameFActualModuleDirectImageFunctor f).map
      (nativeSameFFiniteStructureCechSheafDifferential X 0)) (by
    let F := nativeSameFActualModuleDirectImageFunctor f
    let u := (nativeActualRelativeStructureUnit f).toDirectImageHom
    let a := nativeSameFFiniteStructureCechSheafAugmentation X
    let d := nativeSameFFiniteStructureCechSheafDifferential X 0
    have hz : a ≫ d = 0 := nativeSameFFiniteStructureCechSheafAugmentation_comp_zero X
    change (u ≫ F.map a) ≫ F.map d = 0
    rw [Category.assoc, ← F.map_comp, hz, F.map_zero, Limits.comp_zero])

def nativeSameFFiniteStructureCechAugmentedShortComparison
    (f : X ⟶ Spec R) :
    nativeSameFFiniteStructureCechBaseAugmentedShort f ⟶
      (nativeSameFFiniteStructureCechAugmentedShort X).map
        (nativeSameFActualModuleDirectImageFunctor f) := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  let u := (nativeActualRelativeStructureUnit f).toDirectImageHom
  let a := nativeSameFFiniteStructureCechSheafAugmentation X
  let d := nativeSameFFiniteStructureCechSheafDifferential X 0
  refine ShortComplex.homMk u (𝟙 _) (𝟙 _) ?_ ?_
  · change u ≫ F.map a = (u ≫ F.map a) ≫ 𝟙 _
    rw [Category.comp_id]
  · change 𝟙 _ ≫ F.map d = F.map d ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

theorem nativeSameFFiniteStructureCechAugmentedShortComparison_unit (f : X ⟶ Spec R) :
    (nativeSameFFiniteStructureCechAugmentedShortComparison f).τ₁ =
      (nativeActualRelativeStructureUnit f).toDirectImageHom := rfl

theorem nativeSameFFiniteStructureCechAugmentedShortComparison_isIso (f : X ⟶ Spec R)
    (unitIso : IsIso (nativeActualRelativeStructureUnit f).toDirectImageHom) :
    IsIso (nativeSameFFiniteStructureCechAugmentedShortComparison f) := by
  let v := nativeSameFFiniteStructureCechAugmentedShortComparison f
  letI : IsIso v.τ₁ := unitIso
  letI : IsIso v.τ₂ := by
    change IsIso (𝟙 ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteStructureCechSheafCochains X 0)))
    infer_instance
  letI : IsIso v.τ₃ := by
    change IsIso (𝟙 ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteStructureCechSheafCochains X 1)))
    infer_instance
  exact ShortComplex.isIso_of_isIso v

#print axioms nativeSameFFiniteStructureCechBaseAugmentedShort
#print axioms nativeSameFFiniteStructureCechAugmentedShortComparison_unit
#print axioms nativeSameFFiniteStructureCechAugmentedShortComparison_isIso
end HigherReconstruction.D5ActualAffine
end
