import D5ActualRelativeSectionUnit

/-! Every old endomorphism, not only the free vertex, extends via
the exact affine unit of the same actual pullback. The extension
is fixed by the original ring and module maps, and requires no
new basis or chosen identification of generators. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {T : Y.Modules}
variable (η : NativeActualRelativeSectionUnit g U T) (W : X.Opens)
variable (base : η.IsActualAffineBaseChange W)

def originalEndOnAffine
    (f : Module.End (X.presheaf.obj (op W)) (chartSections W U)) :
    Module.End (nativeActualPullbackRing g W) (chartSections (g ⁻¹ᵁ W) T) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T) :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T) (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have h : IsBaseChange D (η.sectionAt W) := base
  exact h.lift ((η.sectionAt W).comp f)

theorem originalEndOnAffine_reads
    (f : Module.End (X.presheaf.obj (op W)) (chartSections W U)) (x : chartSections W U) :
    η.originalEndOnAffine W base f (η.nat.app (op W) x) = η.nat.app (op W) (f x) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T) :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T) (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have h : IsBaseChange D (η.sectionAt W) := base
  exact h.lift_eq ((η.sectionAt W).comp f) x

theorem originalEndOnAffine_unique
    (f : Module.End (X.presheaf.obj (op W)) (chartSections W U))
    (f' : Module.End (nativeActualPullbackRing g W) (chartSections (g ⁻¹ᵁ W) T))
    (reads : ∀ x : chartSections W U, f' (η.nat.app (op W) x) = η.nat.app (op W) (f x)) :
    f' = η.originalEndOnAffine W base f := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T) :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T) (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have h : IsBaseChange D (η.sectionAt W) := base
  refine h.algHom_ext f' (η.originalEndOnAffine W base f) (fun x => ?_)
  exact (reads x).trans (η.originalEndOnAffine_reads W base f x).symm

#print axioms originalEndOnAffine
#print axioms originalEndOnAffine_reads
#print axioms originalEndOnAffine_unique
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
