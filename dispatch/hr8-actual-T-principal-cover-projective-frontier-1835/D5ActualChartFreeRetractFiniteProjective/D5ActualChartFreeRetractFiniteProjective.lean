import D5ActualChartFreeRetractLocalization
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Finiteness.Basic

/-! The same genuine local split exhibits the actual Γ(T) as finite
projective, not free by a choice of new carrier. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v

theorem nativeActualChartFreeRetract_finite_projective
    {X : Scheme.{u}} {T : X.Modules} {U : X.Opens} {I : Type v} [Fintype I] [DecidableEq I]
    (P : NativeActualChartFreeRetract T U I) (V : X.Opens) (h : V ≤ U) :
    Module.Finite (chartRing V) (chartSections V T) ∧
      Module.Projective (chartRing V) (chartSections V T) := by
  let i : chartSections V T →ₗ[chartRing V] (I → chartRing V) := P.inclusion V h
  let p : (I → chartRing V) →ₗ[chartRing V] chartSections V T := P.projection V h
  letI : Module.Finite (chartRing V) (I → chartRing V) := inferInstance
  letI : Module.Projective (chartRing V) (I → chartRing V) :=
    Module.Projective.of_basis
      (Module.Basis.ofEquivFun (LinearEquiv.refl (chartRing V) (I → chartRing V)))
  exact ⟨Module.Finite.of_surjective p (fun x => ⟨i x, P.split V h x⟩),
    Module.Projective.of_split i p (LinearMap.ext (P.split V h))⟩

#print axioms nativeActualChartFreeRetract_finite_projective
end HigherReconstruction.D5ActualAffine
end
