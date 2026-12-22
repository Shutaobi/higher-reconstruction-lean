import D5ActualMarkedFrameDeterminantTransport

/-! This frame and its overlap transition use the actual section
semilinear unit and exact app map of the given scheme morphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {T : Y.Modules}
variable {I : Type v}

def originalAffineExtendedFrame
    (η : NativeActualRelativeSectionUnit g U T) (W : X.Opens)
    (base : η.IsActualAffineBaseChange W)
    (b : Module.Basis I (X.presheaf.obj (op W)) (chartSections W U)) :
    Module.Basis I (nativeActualPullbackRing g W) (chartSections (g ⁻¹ᵁ W) T) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T) :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T) (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have h : IsBaseChange D (η.sectionAt W) := base
  exact actualScalarExtendedFrame b h

theorem originalAffineExtendedFrame_reads
    (η : NativeActualRelativeSectionUnit g U T) (W : X.Opens)
    (base : η.IsActualAffineBaseChange W)
    (b : Module.Basis I (X.presheaf.obj (op W)) (chartSections W U)) (i : I) :
    η.originalAffineExtendedFrame W base b i = η.nat.app (op W) (b i) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T) :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T) (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have h : IsBaseChange D (η.sectionAt W) := base
  exact (actualScalarExtendedFrame_apply b h i).trans (η.sectionAt_apply W (b i))

theorem originalAffineExtendedFrame_transition_det [Fintype I] [DecidableEq I]
    (η : NativeActualRelativeSectionUnit g U T) (W : X.Opens)
    (base : η.IsActualAffineBaseChange W)
    (b c : Module.Basis I (X.presheaf.obj (op W)) (chartSections W U)) :
    (actualOrderedFrameTransition (η.originalAffineExtendedFrame W base b)
      (η.originalAffineExtendedFrame W base c)).det =
      (g.app W).hom (actualOrderedFrameTransition b c).det := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T) :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T) (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have h : IsBaseChange D (η.sectionAt W) := base
  exact actualOrderedFrameTransition_det_baseChange b c h

#print axioms originalAffineExtendedFrame_reads
#print axioms originalAffineExtendedFrame_transition_det
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
