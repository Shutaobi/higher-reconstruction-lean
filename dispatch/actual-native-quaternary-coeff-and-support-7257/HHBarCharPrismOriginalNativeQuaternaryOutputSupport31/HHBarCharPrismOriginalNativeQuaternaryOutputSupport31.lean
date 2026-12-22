import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryCoeff31

/-! Fixed four-arrow native output support and comparison of the same
native finite output at two sufficiently long cuts. No bar differential
or uniformity in t or inputs is asserted. -/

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

theorem originalPrismNativeQuaternaryCoeff_finite31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ q₄ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j l m s : Bool) (t : k)
    (a : (M.reduced (time m t) (time s t)).X q₁)
    (c : (M.reduced (time l t) (time m t)).X q₂)
    (e : (M.reduced (time j t) (time l t)).X q₃)
    (h : (M.reduced (time i t) (time j t)).X q₄) :
    ∃ K : ℕ, ∀ r ≥ K, originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h = 0 := by
  obtain ⟨K, hK⟩ := z.finite s [(MatrixBar.encode a, m), (MatrixBar.encode c, l), (MatrixBar.encode e, j), (MatrixBar.encode h, i)]
  refine ⟨K, ?_⟩
  intro r hr
  apply Subtype.ext
  change (originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val = (0 : ordinary k I)
  rw [originalPrismNativeQuaternaryCoeff_value31, hK r hr, map_zero]

theorem originalPrismNativeQuaternaryWeighted_cutIndependent31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ q₄ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j l m s : Bool) (t : k)
    (a : (M.reduced (time m t) (time s t)).X q₁)
    (c : (M.reduced (time l t) (time m t)).X q₂)
    (e : (M.reduced (time j t) (time l t)).X q₃)
    (h : (M.reduced (time i t) (time j t)).X q₄) :
    let U : ℕ → (M.reduced (time i t) (time s t)).X (p + q₁ + q₂ + q₃ + q₄ - 3) := fun r =>
      originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
    ∃ K : ℕ, ∀ N₁ N₂ : ℕ, K ≤ N₁ → K ≤ N₂ →
      (∑ r ∈ Finset.range N₁, t ^ r • U r) = ∑ r ∈ Finset.range N₂, t ^ r • U r := by
  intro U
  have hU : ∃ K : ℕ, ∀ r ≥ K, U r = 0 :=
    originalPrismNativeQuaternaryCoeff_finite31 M ad p q₁ q₂ q₃ q₄ z i j l m s t a c e h
  obtain ⟨K, hK⟩ := hU
  have hStable (N : ℕ) (hN : K ≤ N) :
      (∑ r ∈ Finset.range K, t ^ r • U r) = ∑ r ∈ Finset.range N, t ^ r • U r := by
    apply Finset.sum_subset (Finset.range_mono hN)
    intro r _ hr
    have hRank : K ≤ r := Nat.le_of_not_gt (fun hgt => hr (Finset.mem_range.mpr hgt))
    rw [hK r hRank, smul_zero]
  exact ⟨K, fun N₁ N₂ h₁ h₂ => (hStable N₁ h₁).symm.trans (hStable N₂ h₂)⟩

#print axioms originalPrismNativeQuaternaryCoeff_finite31
#print axioms originalPrismNativeQuaternaryWeighted_cutIndependent31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
