import D5ActualRelativeSectionUnit
import D5ActualSpecOpenPresentation

/-! Exact local theorem boundary: Stacks 01I9 supplies the genuine
affine tensor comparison of a specified quasi-coherent pullback.
The comparison must read the already specified section unit on
1 ⊗ x. That reading and no separate affine-base-change certificate
produce the IsActualAffineBaseChange predicate used downstream. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {T : X.Modules} {T' : Y.Modules}

theorem NativeActualRelativeSectionUnit.isActualAffineBaseChange_of_chartComparison
    (η : NativeActualRelativeSectionUnit g T T') (W : X.Opens)
    (P : NativeActualChartModulePullback g W T T')
    (reads : ∀ x : chartSections W T, P.sections x = η.nat.app (op W) x) :
    η.IsActualAffineBaseChange W := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T') :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T') (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T') :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have h : IsBaseChange D (η.sectionAt W) :=
    IsBaseChange.of_equiv P.comparison (fun x => (P.reads x).trans (reads x))
  exact h

structure NativeActualStacks01I9ForChosenUnit (η : NativeActualRelativeSectionUnit g T T') where
  chartComparison : ∀ W : X.Opens, NativeActualSpecOpenPresentation W → NativeActualSpecOpenPresentation (g ⁻¹ᵁ W) →
      NativeActualChartModulePullback g W T T'
  reads : ∀ (W : X.Opens) (hW : NativeActualSpecOpenPresentation W) (hZ : NativeActualSpecOpenPresentation (g ⁻¹ᵁ W)) (x : chartSections W T),
    (chartComparison W hW hZ).sections x = η.nat.app (op W) x

theorem NativeActualStacks01I9ForChosenUnit.affineBaseChange
    {η : NativeActualRelativeSectionUnit g T T'} (hη : NativeActualStacks01I9ForChosenUnit η)
    (W : X.Opens) (hW : NativeActualSpecOpenPresentation W) (hZ : NativeActualSpecOpenPresentation (g ⁻¹ᵁ W)) :
    η.IsActualAffineBaseChange W :=
  η.isActualAffineBaseChange_of_chartComparison W (hη.chartComparison W hW hZ) (hη.reads W hW hZ)

#print axioms NativeActualRelativeSectionUnit.isActualAffineBaseChange_of_chartComparison
#print axioms NativeActualStacks01I9ForChosenUnit.affineBaseChange
end HigherReconstruction.D5ActualAffine
end
