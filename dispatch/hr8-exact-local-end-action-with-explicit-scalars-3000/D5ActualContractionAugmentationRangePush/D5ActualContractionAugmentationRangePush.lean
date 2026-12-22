import D5ActualContractionFreeCoordinatePush

/-! The exact augmentation-range push map, factored through the
injective original augmentation. Its type abbreviates no new module. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} {E : Type u} [Ring E] [Algebra R E]

def nativeActualContractionAugmentationRangePush
    (π : X ⟶ Spec R) (topIso : IsIso π.appTop) {T : X.Modules}
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _) :
    let a := nativeActualContractionGammaHom π
    letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    let F := nativeActualContractionGlobalFreeSplit π topIso j p split
    ∀ (i : End T →ₐ[R] E), Function.Injective i →
      (↥i.range) →ₐ[R] Module.End R (R × LinearMap.ker F.proj) := by
  let a := nativeActualContractionGammaHom π
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  dsimp only
  intro i inj
  exact (nativeActualContractionFreeCoordinatePush π topIso j p split).comp
    (AlgEquiv.ofInjective i inj).symm.toAlgHom

#print axioms nativeActualContractionAugmentationRangePush
end HigherReconstruction.D5ActualAffine
end
