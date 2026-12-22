import D5ActualContractionFreeCoordinatePush

/-! The free column and its true push factor through the exact
range of the given injective actual augmentation. This provides
the u/j/one data of V76 pushed_on_original with the original End
map itself, not a merely abstract representation of its range. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} {E : Type u} [Ring E] [Algebra R E]

theorem nativeActualOriginalAugmentationFreeCoordinatePush
    (π : X ⟶ Spec R) (topIso : IsIso π.appTop)
    {T : X.Modules} (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _) :
    let a := nativeActualContractionGammaHom π
    letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    let F := nativeActualContractionGlobalFreeSplit π topIso j p split
    ∀ (i : End T →ₐ[R] E), Function.Injective i →
      ∃ (u : i.range →ₐ[R] Module.End R (R × LinearMap.ker F.proj))
        (J : (R × LinearMap.ker F.proj) →ₗ[R] i.range),
        u.comp i.rangeRestrict = nativeActualContractionFreeCoordinatePush π topIso j p split ∧
          ∀ x, u (J x) (1,0) = x := by
  let a := nativeActualContractionGammaHom π
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  let F := nativeActualContractionGlobalFreeSplit π topIso j p split
  dsimp only
  intro i inj
  let e := AlgEquiv.ofInjective i inj
  let push := nativeActualContractionFreeCoordinatePush π topIso j p split
  let column := nativeActualContractionFreeCoordinateColumn π topIso j p split
  let u := push.comp e.symm.toAlgHom
  let J := e.toLinearEquiv.toLinearMap.comp column
  refine ⟨u,J, ?_, ?_⟩
  · apply AlgHom.ext
    intro x
    change push (e.symm (e x)) = push x
    rw [e.symm_apply_apply]
  · intro x
    change push (e.symm (e (column x))) (1,0) = x
    rw [e.symm_apply_apply]
    exact nativeActualContractionFreeCoordinateColumn_reads π topIso j p split x

#print axioms nativeActualOriginalAugmentationFreeCoordinatePush
end HigherReconstruction.D5ActualAffine
end
