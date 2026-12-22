import Mathlib.LinearAlgebra.Pi

/-! Lift a rowwise scalar dual factorization to the same given
coordinate target via its specified linear equivalence. No extension
to an arbitrary projective target is asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u
variable {R X Y Z W J : Type u} [CommRing R]
variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
variable [Module R X] [Module R Y] [Module R Z] [Module R W]

theorem actualNativeCovectorProductExact31 (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (e : W ≃ₗ[R] (J → R))
    (h : ∀ φ : Y →ₗ[R] R, (∀ x, φ (f x) = 0) →
      ∃ ψ : Z →ₗ[R] R, ∀ y, ψ (g y) = φ y)
    (φ : Y →ₗ[R] W) (hφ : ∀ x, φ (f x) = 0) :
    ∃ ψ : Z →ₗ[R] W, ∀ y, ψ (g y) = φ y := by
  have hJ (j : J) : ∃ ψ : Z →ₗ[R] R, ∀ y, ψ (g y) = e (φ y) j := by
    let p : Y →ₗ[R] R := (LinearMap.proj j).comp (e.toLinearMap.comp φ)
    have hp (x : X) : p (f x) = 0 := by
      change e (φ (f x)) j = 0
      exact congrFun ((congrArg e (hφ x)).trans (map_zero e)) j
    exact h p hp
  choose ψ hψ using hJ
  refine ⟨e.symm.toLinearMap.comp (LinearMap.pi ψ), ?_⟩
  intro y
  apply e.injective
  change e (e.symm (fun j => ψ j (g y))) = e (φ y)
  rw [e.apply_symm_apply]
  exact funext (fun j => hψ j y)

#print axioms actualNativeCovectorProductExact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
