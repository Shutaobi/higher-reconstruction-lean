import HigherReconstruction.DiagonalBRTVLiteralNativeHomFlatReducedClassEquiv21

/-! Expose the already installed target equivalence at the bundled
boundary. There is no cycle, tensor representative, or call to the
quotient-class evaluator in this declaration. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper (H)
open scoped TensorProduct
universe u v w
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
  {F : A} {k : Type v} {K : Type w} [Field k] [Field K]

theorem literalNativeHomFlatReducedClassEquiv_factors21
    (φ : k →+* A) (ψ : K →+* B) (Q T : Label F) (n : ℤ) :
    let g := algebraMap A B
    let D := H (castProbe Q) (castProbe T)
    let D₁ := H (castProbe (literalEntryCoeffLabel21 g Q)) (castProbe (literalEntryCoeffLabel21 g T))
    let U := B ⊗[A] DiagonalClasses.H D (n+1)
    let W := DiagonalClasses.H D₁ (n+1)
    let V := DiagonalClasses.H (DiagonalTensor.forget ψ D₁) (n+1)
    let e : U ≃ₗ[B] W := literalNativeHomFlatCohomology21 φ ψ Q T n
    let ρ : W ≃+ V := DiagonalDGA.reduceH ψ D₁ (n+1)
    let R₀ : U ≃+ V := literalNativeHomFlatReducedClassEquiv21 φ ψ Q T n
    R₀ = e.toAddEquiv.trans ρ := rfl

#print axioms literalNativeHomFlatReducedClassEquiv_factors21
end HigherReconstruction.PointRecovery.Morita.Z2
end
