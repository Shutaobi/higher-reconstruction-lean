import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvenCompare31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvolutionAt31

/-! Zero source differential is read before specializing to the large
polyvector window type. Normalizing the exact frozen scalar row on
abstract coefficient modules avoids expanding the windows in a rewrite
of their combined form/tensor operations. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open HigherReconstruction.OddRoof.CompletedInterval (bracket)
open scoped TensorProduct
variable {k V U E : Type} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup U] [Module k U] [AddCommGroup E] [Module k E]

theorem even_fromZeroHorizontalReads31 (R : V →ₗ[k] V →ₗ[k] E)
    (x : V ⊗[k] Polynomial k) (B C : E ⊗[k] Forms k 1)
    (hc : C = (2:k)⁻¹ • B)
    (hb : B = binary 1 0 0 0 R ((polyPiece31 k).lTensor V x) ((polyPiece31 k).lTensor V x)) :
    C = 0 ↔ (2:k)⁻¹ • bracket R x x = 0 := by
  let D : V →ₗ[k] E := 0
  have hc' : C = (0 : E ⊗[k] Forms k 1) + (2:k)⁻¹ • B :=
    hc.trans (zero_add _).symm
  have hh : (0 : E ⊗[k] Forms k 1) = D.rTensor (Forms k 1)
      ((poly31 k).toLinearMap.lTensor V x) := by
    rw [show D = 0 from rfl, LinearMap.rTensor_zero, LinearMap.zero_apply]
  have h := even_fromOriginalReads31 D R x 0 B C hc' hh hb
  rw [show D = 0 from rfl, LinearMap.rTensor_zero, LinearMap.zero_apply, zero_add] at h
  exact h

variable [CharZero k]

theorem evolution_fromZeroHorizontalReads31
    (R : V →ₗ[k] U →ₗ[k] V) (L : U →ₗ[k] V →ₗ[k] V)
    (hs : ∀ v u, L u v = R v u)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k)
    (y₁ : U ⊗[k] ↥(piece k 1 1)) (T B₀ B₁ C : V ⊗[k] Forms k 1)
    (hc : C = T + (2:k)⁻¹ • (B₀ + B₁))
    (hv : T = (dpoly31 k).lTensor V (Polynomial.derivative.lTensor V x))
    (h₀ : B₀ = binary 1 (-1) 0 1 R ((polyPiece31 k).lTensor V x) y₁)
    (h₁ : B₁ = binary 1 0 1 0 L y₁ ((polyPiece31 k).lTensor V x))
    (hy : y₁ = -((dpolyPiece31 k).lTensor U y)) :
    C = 0 ↔ Polynomial.derivative.lTensor V x = bracket R x y := by
  let D : U →ₗ[k] V := 0
  have hc' : C = (0 : V ⊗[k] Forms k 1) + T + (2:k)⁻¹ • (B₀ + B₁) := by
    rw [zero_add]
    exact hc
  have hh : (0 : V ⊗[k] Forms k 1) =
      D.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U y₁) := by
    rw [show D = 0 from rfl, LinearMap.rTensor_zero, LinearMap.zero_apply]
  have h := evolution_fromOriginalReads31 D R L hs x y y₁ 0 T B₀ B₁ C hc' hh hv h₀ h₁ hy
  rw [show D = 0 from rfl, LinearMap.rTensor_zero, LinearMap.zero_apply, zero_add] at h
  exact h

#print axioms even_fromZeroHorizontalReads31
#print axioms evolution_fromZeroHorizontalReads31
end HigherReconstruction.HRForms.Line
end
