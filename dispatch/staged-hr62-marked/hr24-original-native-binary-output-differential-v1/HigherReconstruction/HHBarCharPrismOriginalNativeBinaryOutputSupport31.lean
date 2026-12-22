import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryCoeff31

/-! The same actual native output has finite support at a fixed pair;
one can form each finite weighted sum on that very Hom carrier. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism
open scoped BigOperators

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

theorem originalPrismNativeBinaryCoeff_finite31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂) :
    ∃ K : ℕ, ∀ r ≥ K, originalPrismNativeBinaryCoeff31 M ad p q₁ q₂ z r i j l t a c = 0 := by
  obtain ⟨K, hK⟩ := z.finite l [(MatrixBar.encode a, j), (MatrixBar.encode c, i)]
  refine ⟨K, ?_⟩
  intro r hr
  apply Subtype.ext
  change (originalPrismNativeBinaryCoeff31 M ad p q₁ q₂ z r i j l t a c).val = (0 : ordinary k I)
  rw [originalPrismNativeBinaryCoeff_value31, hK r hr, map_zero]

def originalPrismNativeBinaryWeighted31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (N : ℕ) (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂) :
    (M.reduced (time i t) (time l t)).X (p + q₁ + q₂ - 1) :=
  ∑ r ∈ Finset.range N, t ^ r • originalPrismNativeBinaryCoeff31 M ad p q₁ q₂ z r i j l t a c

#print axioms originalPrismNativeBinaryCoeff_finite31
#print axioms originalPrismNativeBinaryWeighted31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
