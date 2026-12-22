import HigherReconstruction.HHBarCharPrismOriginalNativeTypedPath31
import HigherReconstruction.HHBarCharPrismOriginalNativeTypedAdjacentCensus31
import HigherReconstruction.HHBarCharPrismOriginalNativeTypedFaceSum31
import HigherReconstruction.HHBarCharPrismOriginalRawAdjacentEnumeration31
import HigherReconstruction.HHBarCharPrismOriginalRawAdjacentMergeSum31

/-! The same finite ordered adjacent list gives an actual native
coefficient sum. Each original occurrence contributes once, and no
extra scalar sign is inserted: parity is already in the word. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}


def originalPrismNativeAdjacentFaceRows31 (ad : Adapted T b)
    (w : DiagonalBar.Prism.Path k (Index k T)) :
    List (k × DiagonalBar.Prism.Path k (Index k T)) :=
  (originalPrismWordAdjacentSlots31 w).map
    (fun u => ((1 : k), originalPrismWordAdjacentCollapsed31 (source ad) u))

theorem originalPrismNativeAdjacentFaceRows_length31 (ad : Adapted T b)
    (w : DiagonalBar.Prism.Path k (Index k T)) :
    (originalPrismNativeAdjacentFaceRows31 ad w).length =
      (originalPrismWordAdjacentSlots31 w).length := by
  simp only [originalPrismNativeAdjacentFaceRows31, List.length_map]

theorem originalPrismNativeAdjacentFaceRows_typed31
    (M : Omission T b) (ad : Adapted T b) (t : k)
    {i j : Bool} {q : ℤ} {w : DiagonalBar.Prism.Path k (Index k T)}
    (h : OriginalPrismNativeTypedPath31 M t i j q w) :
    ∀ u ∈ originalPrismNativeAdjacentFaceRows31 ad w,
      OriginalPrismNativeTypedPath31 M t i j (q + 1) u.2 := by
  intro u hu
  change u ∈ (originalPrismWordAdjacentSlots31 w).map
    (fun v => ((1 : k), originalPrismWordAdjacentCollapsed31 (source ad) v)) at hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  exact originalPrismNativeTypedPath_adjacentCensus31 M ad t h v hv

theorem originalPrismNativeAdjacentFaceRows_read31
    (ad : Adapted T b) (F : DiagonalBar.Prism.Family k (Index k T))
    (i : Bool) (w : DiagonalBar.Prism.Path k (Index k T)) :
    originalPrismRawWeightedFaceSum31 F i (originalPrismNativeAdjacentFaceRows31 ad w) =
      originalPrismWordConstantMerges31 (source ad) (DiagonalBar.Prism.ev F i) w := by
  unfold originalPrismRawWeightedFaceSum31 originalPrismNativeAdjacentFaceRows31
  rw [List.map_map, originalPrismWordConstantMerges_adjacentSum31]
  have h : (fun u : OriginalPrismWordAdjacentSlot31 k (Index k T) =>
        (1 : k) • DiagonalBar.Prism.ev F i (originalPrismWordAdjacentCollapsed31 (source ad) u)) =
      originalPrismWordAdjacentValue31 (source ad) (DiagonalBar.Prism.ev F i) := by
    funext u
    exact (one_smul k _).trans
      (originalPrismWordAdjacentCollapsed_value31 (source ad) (DiagonalBar.Prism.ev F i) u)
  exact congrArg (fun f => ((originalPrismWordAdjacentSlots31 w).map f).sum) h

def originalPrismNativeTypedAdjacentFaceSum31
    (M : Omission T b) (ad : Adapted T b) (p q : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j : Bool) (t : k) (w : DiagonalBar.Prism.Path k (Index k T))
    (h : OriginalPrismNativeTypedPath31 M t i j q w) :
    (M.reduced (time j t) (time i t)).X ((q + 1) + p + 1) :=
  originalPrismNativeTypedFaceSum31 M ad p (q + 1) z r i j t
    (originalPrismNativeAdjacentFaceRows31 ad w) (originalPrismNativeAdjacentFaceRows_typed31 M ad t h)

theorem originalPrismNativeTypedAdjacentFaceSum_encode31
    (M : Omission T b) (ad : Adapted T b) (p q : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j : Bool) (t : k) (w : DiagonalBar.Prism.Path k (Index k T))
    (h : OriginalPrismNativeTypedPath31 M t i j q w) :
    MatrixBar.encode (originalPrismNativeTypedAdjacentFaceSum31 M ad p q z r i j t w h) =
      originalPrismWordConstantMerges31 (source ad) (DiagonalBar.Prism.ev (z.co r) i) w :=
  (originalPrismNativeTypedFaceSum_encode31 M ad p (q + 1) z r i j t
    (originalPrismNativeAdjacentFaceRows31 ad w)
    (originalPrismNativeAdjacentFaceRows_typed31 M ad t h)).trans
      (originalPrismNativeAdjacentFaceRows_read31 ad (z.co r) i w)

#print axioms originalPrismNativeAdjacentFaceRows31
#print axioms originalPrismNativeAdjacentFaceRows_length31
#print axioms originalPrismNativeAdjacentFaceRows_typed31
#print axioms originalPrismNativeAdjacentFaceRows_read31
#print axioms originalPrismNativeTypedAdjacentFaceSum31
#print axioms originalPrismNativeTypedAdjacentFaceSum_encode31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
