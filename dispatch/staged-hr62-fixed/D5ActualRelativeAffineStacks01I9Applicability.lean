import D5ActualRelativeSectionUnit
import D5ActualAtlasFiniteIntersectionCore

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
  chartComparison : ∀ W : X.Opens, IsAffineOpen W → IsAffineOpen (g ⁻¹ᵁ W) →
      NativeActualChartModulePullback g W T T'
  reads : ∀ (W : X.Opens) (hW : IsAffineOpen W) (hZ : IsAffineOpen (g ⁻¹ᵁ W)) (x : chartSections W T),
    (chartComparison W hW hZ).sections x = η.nat.app (op W) x

theorem NativeActualStacks01I9ForChosenUnit.affineBaseChange
    {η : NativeActualRelativeSectionUnit g T T'} (hη : NativeActualStacks01I9ForChosenUnit η)
    (W : X.Opens) (hW : IsAffineOpen W) (hZ : IsAffineOpen (g ⁻¹ᵁ W)) :
    η.IsActualAffineBaseChange W :=
  η.isActualAffineBaseChange_of_chartComparison W (hη.chartComparison W hW hZ) (hη.reads W hW hZ)

theorem nativeActualFiniteNonemptyIntersection_affine_of_pair
    {I : Type v} (U : I → X.Opens) (affine : ∀ i, IsAffineOpen (U i))
    (pair : ∀ (A B : X.Opens), IsAffineOpen A → IsAffineOpen B → IsAffineOpen (A ⊓ B))
    (s : Finset I) (hs : s.Nonempty) :
    IsAffineOpen (nativeAtlasFiniteIntersection U s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    by_cases ht : s.Nonempty
    · change IsAffineOpen ((insert i s : Finset I).inf U)
      rw [Finset.inf_insert]
      exact pair (U i) (nativeAtlasFiniteIntersection U s) (affine i) (ih ht)
    · have h : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst s
      change IsAffineOpen ((insert i (∅ : Finset I)).inf U)
      simpa only [Finset.inf_insert, Finset.inf_empty, inf_top_eq] using affine i

#print axioms NativeActualRelativeSectionUnit.isActualAffineBaseChange_of_chartComparison
#print axioms NativeActualStacks01I9ForChosenUnit.affineBaseChange
#print axioms nativeActualFiniteNonemptyIntersection_affine_of_pair
end HigherReconstruction.D5ActualAffine
end
