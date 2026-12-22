import HR67SameFMarkedGlobalEndPush
import HR67SameFMarkedCornerMaps

/-! Read the second marked projector on the same literal global
sections of the original sheaf summand. The evaluation is 8081's
marked map throughout; no new choice of M or geometry is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory

universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}
variable (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
variable {T : X.Modules} (j : nativeStructureModule X ⟶ T)
  (p : T ⟶ nativeStructureModule X) (split : j ≫ p = 𝟙 _)
variable (S : NativeActualMarkedModuleSummand T (1 - End.of (p ≫ j)))

theorem nativeSameFMarkedGlobalEndPush_complement
    (r : R) (m : NativeActualGlobalSections S.summand) :
    let a := nativeActualContractionGammaHom f
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    nativeSameFMarkedGlobalEndPush f topIso j p split S
      (nativeSameFMarkedCornerVertex j p (some ())) (r, m) = (0, m) := by
  let a := nativeActualContractionGammaHom f
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R (NativeActualGlobalSections S.summand) :=
    nativeActualGlobalSectionBaseModule a S.summand
  let τ := nativeSameFMarkedGlobalEndPush f topIso j p split S
  let e₀ : End T := End.of (p ≫ j)
  have hf : τ e₀ (r, m) = (r, 0) :=
    nativeSameFMarkedGlobalEndPush_free f topIso j p split S r m
  change τ (1 - e₀) (r, m) = (0, m)
  rw [map_sub, map_one]
  change (r, m) - τ e₀ (r, m) = (0, m)
  rw [hf]
  change (r - r, m - 0) = (0, m)
  rw [sub_self, sub_zero]

#print axioms nativeSameFMarkedGlobalEndPush_complement
end HigherReconstruction.D5ActualAffine
end
