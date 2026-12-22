import HigherReconstruction.DiagonalExteriorOperators
import HigherReconstruction.DiagonalOrdinaryK

/-! The ordinary point factorization has only the two visible exterior
bands. We use its actual Laurent basis, not a filtered matrix supplied
as a second model. -/
noncomputable section
namespace HigherReconstruction.DiagonalOrdinary.PVWeight
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalOperators
open CompletedDiagonalSpecialization DiagonalWeights DiagonalMixed
open DiagonalOrdinary DiagonalExterior ExteriorFiniteBasis
open scoped Classical

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]

def cPart (k : Type u) (I : Type v) [Field k] [Fintype I] : E (P k I) I :=
  contract (rowAll (fun i => (X i : P k I)))

def wPart (b : I → P k I) : E (P k I) I := wedge b

variable (b : I → P k I) (i j : Leg I)

theorem coefficients :
    coeffs (D b) i j =
      AddMonoidAlgebra.single 0 (coeffs (cPart k I) i j) +
        AddMonoidAlgebra.single 1 (coeffs (wPart b) i j) := by
  let φ : P k I →+* Target k I := algebraMap _ _
  let u : Target k I := AddMonoidAlgebra.single 1 (1 : P k I)
  have cv : u • (fun a : I => φ (b a)) = fun a => AddMonoidAlgebra.single 1 (b a) := by
    funext a
    change AddMonoidAlgebra.single (1 : ℤ) (1 : P k I) *
      AddMonoidAlgebra.single 0 (b a) = _
    rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  have hc : D b = changeRing I φ (cPart k I) + u • changeRing I φ (wPart b) := by
    (rw [cPart, wPart, change_contract, change_wedge, ← map_smul, cv]; rfl)
  rw [hc]
  change (exteriorPiBasis (Target k I) I).repr
    ((changeRing I φ (cPart k I) + u • changeRing I φ (wPart b))
      (exteriorPiBasis (Target k I) I j)) i = _
  rw [LinearMap.add_apply, map_add, Finsupp.add_apply]
  change coeffs (changeRing I φ (cPart k I)) i j +
    coeffs (u • changeRing I φ (wPart b)) i j = _
  rw [change_coeffs, coeffs_smul, change_coeffs]
  change AddMonoidAlgebra.single (0 : ℤ) (coeffs (cPart k I) i j) +
    AddMonoidAlgebra.single 1 (1 : P k I) *
      AddMonoidAlgebra.single 0 (coeffs (wPart b) i j) = _
  rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]

include b in
theorem contraction_outside (h : len I i ≠ len I j - 1) :
    coeffs (cPart k I) i j = 0 := by
  have q₀ : (2 : ℤ) * 0 ≠ 1 + len I i - len I j := by omega
  have z : coeffs (D b) i j 0 = 0 := (D_degree b i j) 0 q₀
  rw [coefficients] at z
  simpa [Finsupp.add_apply, AddMonoidAlgebra.single_apply] using z

theorem wedge_outside (h : len I i ≠ len I j + 1) :
    coeffs (wPart b) i j = 0 := by
  have q₁ : (2 : ℤ) * 1 ≠ 1 + len I i - len I j := by omega
  have z : coeffs (D b) i j 1 = 0 := (D_degree b i j) 1 q₁
  rw [coefficients] at z
  simpa [Finsupp.add_apply, AddMonoidAlgebra.single_apply] using z

theorem banded (h₀ : len I i ≠ len I j - 1) (h₁ : len I i ≠ len I j + 1) :
    coeffs (D b) i j = 0 := by
  simp only [coefficients, contraction_outside b i j h₀, wedge_outside b i j h₁,
    AddMonoidAlgebra.single_zero, zero_add]

#print axioms coefficients
#print axioms contraction_outside
#print axioms wedge_outside
#print axioms banded
end HigherReconstruction.DiagonalOrdinary.PVWeight
end
