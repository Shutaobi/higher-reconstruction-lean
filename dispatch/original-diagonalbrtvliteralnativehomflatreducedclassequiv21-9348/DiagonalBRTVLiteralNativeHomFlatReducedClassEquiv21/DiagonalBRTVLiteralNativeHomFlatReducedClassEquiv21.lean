import HigherReconstruction.DiagonalBRTVLiteralNativeHomFlatCohomology21
import HigherReconstruction.DiagonalDGAClasses

/-! The target half on the exact literal coefficient-refolded labels.
Restrict the original completed flat cohomology equivalence, not the
entire original category or the carried q_R marking. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper (H)
open DiagonalTower (Cochain)
open scoped TensorProduct
universe u v w
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
  {F : A} {k : Type v} {K : Type w} [Field k] [Field K]

def literalNativeHomFlatReducedClassEquiv21
    (φ : k →+* A) (ψ : K →+* B) (Q T : Label F) (n : ℤ) :
    let g := algebraMap A B
    let D := H (castProbe Q) (castProbe T)
    let D₁ := H (castProbe (literalEntryCoeffLabel21 g Q)) (castProbe (literalEntryCoeffLabel21 g T))
    (B ⊗[A] DiagonalClasses.H D (n+1)) ≃+
      DiagonalClasses.H (DiagonalTensor.forget ψ D₁) (n+1) :=
  let g := algebraMap A B
  let D : Cochain A := H (castProbe Q) (castProbe T)
  let D₁ : Cochain B := H (castProbe (literalEntryCoeffLabel21 g Q)) (castProbe (literalEntryCoeffLabel21 g T))
  let e : (B ⊗[A] DiagonalClasses.H D (n+1)) ≃ₗ[B] DiagonalClasses.H D₁ (n+1) :=
    literalNativeHomFlatCohomology21 φ ψ Q T n
  let ρ : DiagonalClasses.H D₁ (n+1) ≃+ DiagonalClasses.H (DiagonalTensor.forget ψ D₁) (n+1) :=
    DiagonalDGA.reduceH ψ D₁ (n+1)
  e.toAddEquiv.trans ρ

#print axioms literalNativeHomFlatReducedClassEquiv21
end HigherReconstruction.PointRecovery.Morita.Z2
end
