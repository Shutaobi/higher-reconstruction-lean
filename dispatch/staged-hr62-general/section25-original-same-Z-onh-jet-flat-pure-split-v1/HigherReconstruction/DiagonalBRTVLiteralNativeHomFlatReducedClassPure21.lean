import HigherReconstruction.DiagonalBRTVLiteralNativeHomFlatReducedClassEquiv21

/-! Pure class read for the already installed flat target factor. Work
over general A and B before introducing any completed chart orbit, so
the target restriction is typed at its own cohomology carrier. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper (H)
open DiagonalClasses (cycles cls onCycles)
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u v w
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
  {F : A} {k : Type v} {K : Type w} [Field k] [Field K]

theorem literalNativeHomFlatReducedClassEquiv_tmul_cls21
    (φ : k →+* A) (ψ : K →+* B) (Q T : Label F) (n : ℤ) (b : B)
    (z : cycles (H (castProbe Q) (castProbe T)) (n+1)) :
    let g := algebraMap A B
    let D := H (castProbe Q) (castProbe T)
    let D₁ := H (castProbe (literalEntryCoeffLabel21 g Q)) (castProbe (literalEntryCoeffLabel21 g T))
    let x : B ⊗[A] DiagonalClasses.H D (n+1) := b ⊗ₜ[A] cls D (n+1) z
    let R₀ := literalNativeHomFlatReducedClassEquiv21 φ ψ Q T n
    R₀ x = DiagonalDGA.reduceH ψ D₁ (n+1)
      (cls D₁ (n+1) (onCycles (literalNativeHomCoefficientTensorChain21 φ ψ Q T) (n+1)
        (nativeCoefficientTensorCycles21 B D (n+1) (b ⊗ₜ[A] z)))) := by
  intro g D D₁ x R₀
  let e : (B ⊗[A] DiagonalClasses.H D (n+1)) ≃ₗ[B] DiagonalClasses.H D₁ (n+1) :=
    literalNativeHomFlatCohomology21 φ ψ Q T n
  let ρ : DiagonalClasses.H D₁ (n+1) ≃+
      DiagonalClasses.H (DiagonalTensor.forget ψ D₁) (n+1) :=
    DiagonalDGA.reduceH ψ D₁ (n+1)
  have hApp : R₀ x = ρ (e x) := rfl
  exact hApp.trans (congrArg (fun q : DiagonalClasses.H D₁ (n+1) => ρ q)
    (literalNativeHomFlatCohomology_tmul_cls21 φ ψ Q T n b z))

#print axioms literalNativeHomFlatReducedClassEquiv_tmul_cls21
end HigherReconstruction.PointRecovery.Morita.Z2
end
