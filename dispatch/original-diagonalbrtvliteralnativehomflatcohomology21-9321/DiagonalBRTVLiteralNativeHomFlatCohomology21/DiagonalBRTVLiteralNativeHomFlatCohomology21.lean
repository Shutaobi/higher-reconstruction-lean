import HigherReconstruction.DiagonalBRTVLiteralNativeHomCoefficientTensorChain21
import HigherReconstruction.DiagonalBRTVNativeCochainFlatCohomology21

/-! Comparison on the actual original Upper Hom classes of the original
and coefficient-refolded labels. Apply the flat native quotient theorem
and the explicit literal signed chain comparison on these same objects. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper (H)
open DiagonalClasses (cycles cls onCycles)
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u v w
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] {F : A}
  {k : Type v} {K : Type w} [Field k] [Field K]
local notation "g₀" => algebraMap A B

def literalNativeHomFlatCohomology21 (φ : k →+* A) (ψ : K →+* B) (Q T : Label F) (n : ℤ) :
    (B ⊗[A] DiagonalClasses.H (H (castProbe Q) (castProbe T)) (n+1)) ≃ₗ[B]
      DiagonalClasses.H (H (castProbe (literalEntryCoeffLabel21 g₀ Q))
        (castProbe (literalEntryCoeffLabel21 g₀ T))) (n+1) :=
  (nativeFlatCohomologyWithCycleRead21 B (H (castProbe Q) (castProbe T)) n).val.trans
    (DiagonalClasses.iso (literalNativeHomCoefficientTensorChain21 φ ψ Q T)
      (literalNativeHomCoefficientTensorChain_quasi21 φ ψ Q T) (n+1))

theorem literalNativeHomFlatCohomology_tmul_cls21 (φ : k →+* A) (ψ : K →+* B)
    (Q T : Label F) (n : ℤ) (b : B) (z : cycles (H (castProbe Q) (castProbe T)) (n+1)) :
    literalNativeHomFlatCohomology21 φ ψ Q T n (b ⊗ₜ[A] cls (H (castProbe Q) (castProbe T)) (n+1) z) =
      cls (H (castProbe (literalEntryCoeffLabel21 g₀ Q)) (castProbe (literalEntryCoeffLabel21 g₀ T))) (n+1)
        (onCycles (literalNativeHomCoefficientTensorChain21 φ ψ Q T) (n+1)
          (nativeCoefficientTensorCycles21 B (H (castProbe Q) (castProbe T)) (n+1) (b ⊗ₜ[A] z))) := by
  change DiagonalClasses.iso (literalNativeHomCoefficientTensorChain21 φ ψ Q T)
    (literalNativeHomCoefficientTensorChain_quasi21 φ ψ Q T) (n+1)
      ((nativeFlatCohomologyWithCycleRead21 B (H (castProbe Q) (castProbe T)) n).val
        (b ⊗ₜ[A] cls (H (castProbe Q) (castProbe T)) (n+1) z)) = _
  rw [nativeFlatCohomology_tmul_cls21,DiagonalClasses.iso_cls]

#print axioms literalNativeHomFlatCohomology21
#print axioms literalNativeHomFlatCohomology_tmul_cls21

end HigherReconstruction.PointRecovery.Morita.Z2
end
