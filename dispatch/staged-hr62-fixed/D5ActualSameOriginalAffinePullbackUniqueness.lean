import D5ActualRelativeSectionUnit

/-! Two certified pullback units from the same original sheaf along the
same morphism induce a unique comparison on each actual affine chart.
Use only the universal property of the literal tensor map. The
comparison preserves every original endomorphism with the stipulated
actual unit reads, hence in particular the distinguished O projector. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}
variable (W : X.Opens) (η₁ : NativeActualRelativeSectionUnit g U V₁) (η₂ : NativeActualRelativeSectionUnit g U V₂)
variable (h₁ : η₁.IsActualAffineBaseChange W) (h₂ : η₂.IsActualAffineBaseChange W)

def actualSameOriginalAffinePullbackIso :
    chartSections (g ⁻¹ᵁ W) V₁ ≃ₗ[nativeActualPullbackRing g W] chartSections (g ⁻¹ᵁ W) V₂ := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  exact (η₁.chartPullback W h₁).comparison.symm.trans (η₂.chartPullback W h₂).comparison

theorem actualSameOriginalAffinePullbackIso_reads (x : chartSections W U) :
    actualSameOriginalAffinePullbackIso W η₁ η₂ h₁ h₂ (η₁.nat.app (op W) x) = η₂.nat.app (op W) x := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  let P₁ := η₁.chartPullback W h₁
  let P₂ := η₂.chartPullback W h₂
  have e₁ : P₁.comparison ((1 : D) ⊗ₜ[R] x) = η₁.nat.app (op W) x :=
    (P₁.reads x).trans (η₁.chartPullback_reads_unit W h₁ x)
  change P₂.comparison (P₁.comparison.symm (η₁.nat.app (op W) x)) = η₂.nat.app (op W) x
  rw [← e₁, LinearEquiv.symm_apply_apply]
  exact (P₂.reads x).trans (η₂.chartPullback_reads_unit W h₂ x)

theorem actualSameOriginalAffinePullbackIso_unique
    (F : chartSections (g ⁻¹ᵁ W) V₁ →ₗ[nativeActualPullbackRing g W] chartSections (g ⁻¹ᵁ W) V₂)
    (reads : ∀ x : chartSections W U, F (η₁.nat.app (op W) x) = η₂.nat.app (op W) x) :
    F = (actualSameOriginalAffinePullbackIso W η₁ η₂ h₁ h₂).toLinearMap := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) V₁) :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) V₁) (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) V₁) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have base : IsBaseChange D (η₁.sectionAt W) := h₁
  refine base.algHom_ext _ _ (fun x => ?_)
  exact (reads x).trans (actualSameOriginalAffinePullbackIso_reads W η₁ η₂ h₁ h₂ x).symm

theorem actualSameOriginalAffinePullbackIso_intertwines
    (a : Module.End (X.presheaf.obj (op W)) (chartSections W U))
    (a₁ : Module.End (nativeActualPullbackRing g W) (chartSections (g ⁻¹ᵁ W) V₁))
    (a₂ : Module.End (nativeActualPullbackRing g W) (chartSections (g ⁻¹ᵁ W) V₂))
    (reads₁ : ∀ x : chartSections W U, a₁ (η₁.nat.app (op W) x) = η₁.nat.app (op W) (a x))
    (reads₂ : ∀ x : chartSections W U, a₂ (η₂.nat.app (op W) x) = η₂.nat.app (op W) (a x)) :
    (actualSameOriginalAffinePullbackIso W η₁ η₂ h₁ h₂).toLinearMap.comp a₁ =
      a₂.comp (actualSameOriginalAffinePullbackIso W η₁ η₂ h₁ h₂).toLinearMap := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) V₁) :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) V₁) (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) V₁) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e := actualSameOriginalAffinePullbackIso W η₁ η₂ h₁ h₂
  have base : IsBaseChange D (η₁.sectionAt W) := h₁
  refine base.algHom_ext _ _ (fun x => ?_)
  change e (a₁ (η₁.nat.app (op W) x)) = a₂ (e (η₁.nat.app (op W) x))
  rw [reads₁ x, actualSameOriginalAffinePullbackIso_reads W η₁ η₂ h₁ h₂ (a x),
    actualSameOriginalAffinePullbackIso_reads W η₁ η₂ h₁ h₂ x, reads₂ x]

#print axioms actualSameOriginalAffinePullbackIso_reads
#print axioms actualSameOriginalAffinePullbackIso_unique
#print axioms actualSameOriginalAffinePullbackIso_intertwines
end HigherReconstruction.D5ActualAffine
end
