import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryWeightedOutput31

/-! Native output support on a single original typed ternary word and
its direct finite-range stability, independently of the balance. -/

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

theorem originalPrismNativeTernaryCoeff_finite31
    (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j l m : Bool) (t : k)
    (a : (M.reduced (time l t) (time m t)).X q₁)
    (c : (M.reduced (time j t) (time l t)).X q₂)
    (e : (M.reduced (time i t) (time j t)).X q₃) :
    ∃ K : ℕ, ∀ r ≥ K, originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e = 0 := by
  obtain ⟨K, hK⟩ := z.finite m [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]
  refine ⟨K, ?_⟩
  intro r hr
  apply Subtype.ext
  change (originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val = (0 : ordinary k I)
  rw [originalPrismNativeTernaryCoeff_value31, hK r hr, map_zero]

theorem originalPrismNativeTernaryWeighted_stable31
    (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j l m : Bool) (t : k)
    (a : (M.reduced (time l t) (time m t)).X q₁)
    (c : (M.reduced (time j t) (time l t)).X q₂)
    (e : (M.reduced (time i t) (time j t)).X q₃) :
    ∃ K : ℕ, ∀ N ≥ K,
      originalPrismNativeTernaryWeighted31 M ad p q₁ q₂ q₃ z N i j l m t a c e =
        originalPrismNativeTernaryWeighted31 M ad p q₁ q₂ q₃ z K i j l m t a c e := by
  obtain ⟨K, hK⟩ := originalPrismNativeTernaryCoeff_finite31 M ad p q₁ q₂ q₃ z i j l m t a c e
  refine ⟨K, ?_⟩
  intro N hN
  let U (r : ℕ) := originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e
  change (∑ r ∈ Finset.range N, t ^ r • U r) = ∑ r ∈ Finset.range K, t ^ r • U r
  symm
  apply Finset.sum_subset (Finset.range_mono hN)
  intro r _ hr
  have hRank : K ≤ r := Nat.le_of_not_gt (fun h => hr (Finset.mem_range.mpr h))
  have hU : U r = 0 := hK r hRank
  rw [hU, smul_zero]

#print axioms originalPrismNativeTernaryCoeff_finite31
#print axioms originalPrismNativeTernaryWeighted_stable31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
