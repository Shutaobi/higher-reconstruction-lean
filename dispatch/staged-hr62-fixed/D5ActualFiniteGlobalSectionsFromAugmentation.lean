import D5ActualOriginalGlobalSectionColumn
import Mathlib.Algebra.Module.FinitePresentation

/-! The actual free column makes Γ(T) a quotient of the original
global End(T) under evaluation at j(1). Thus its finite presentation
follows from the finite genuine augmentation range over a Noetherian
base; no global projectivity or pushforward result is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : Type u} [CommRing R]

def nativeActualGlobalEndEvalAtOriginalUnit
    (a : R →+* chartRing (⊤ : X.Opens)) {T : X.Modules}
    (j : nativeStructureModule X ⟶ T) :
    letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    End T →ₗ[R] NativeActualGlobalSections T := by
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  let x₀ : NativeActualGlobalSections T :=
    j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))
  exact (LinearMap.applyₗ (R := R) (M := NativeActualGlobalSections T)
    (M₂ := NativeActualGlobalSections T) x₀).comp (nativeActualGlobalEndPush a T).toLinearMap

theorem nativeActualGlobalEndEvalAtOriginalUnit_surjective
    (a : R →+* chartRing (⊤ : X.Opens)) {T : X.Modules}
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _) :
    Function.Surjective (nativeActualGlobalEndEvalAtOriginalUnit a j) := by
  intro x
  exact ⟨nativeActualOriginalGlobalSectionColumn a p x,
    nativeActualOriginalGlobalSectionColumn_reads a p j split x⟩

theorem nativeActualGlobalSections_finite_of_original_split
    (a : R →+* chartRing (⊤ : X.Opens)) {T : X.Modules}
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _)
    (finiteEnd : letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
      Module.Finite R (End T)) :
    letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    Module.Finite R (NativeActualGlobalSections T) := by
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module.Finite R (End T) := finiteEnd
  exact Module.Finite.of_surjective (nativeActualGlobalEndEvalAtOriginalUnit a j)
    (nativeActualGlobalEndEvalAtOriginalUnit_surjective a j p split)

theorem nativeActualGlobalSections_finitelyPresented_of_augmentation_range
    [IsNoetherianRing R] {E : Type u} [Ring E] [Algebra R E]
    (a : R →+* chartRing (⊤ : X.Opens)) {T : X.Modules}
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _) :
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    ∀ (i : End T →ₐ[R] E), Function.Injective i → Module.Finite R i.range →
      Module.FinitePresentation R (NativeActualGlobalSections T) := by
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  dsimp only
  intro i inj finite
  letI : Module.Finite R (↥i.range) := finite
  letI : Module.Finite R (End T) := Module.Finite.equiv (AlgEquiv.ofInjective i inj).toLinearEquiv.symm
  letI : Module.Finite R (NativeActualGlobalSections T) :=
    nativeActualGlobalSections_finite_of_original_split a j p split inferInstance
  exact Module.finitePresentation_of_finite R (NativeActualGlobalSections T)

#print axioms nativeActualGlobalEndEvalAtOriginalUnit
#print axioms nativeActualGlobalEndEvalAtOriginalUnit_surjective
#print axioms nativeActualGlobalSections_finite_of_original_split
#print axioms nativeActualGlobalSections_finitelyPresented_of_augmentation_range
end HigherReconstruction.D5ActualAffine
end
