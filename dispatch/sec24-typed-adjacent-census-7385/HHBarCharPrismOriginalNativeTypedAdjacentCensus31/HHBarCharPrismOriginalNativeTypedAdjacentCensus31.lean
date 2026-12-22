import HigherReconstruction.HHBarCharPrismOriginalNativeTypedPath31
import HigherReconstruction.HHBarCharPrismOriginalNativeWordCons31
import HigherReconstruction.HHBarCharPrismOriginalRawAdjacentEnumeration31
import HigherReconstruction.HHBarCharPrismOriginalRawAdjacentMergeSum31
import HigherReconstruction.HHBarCharPrismOriginalNativeSignedMiddleEncode31

/-! The exact original collapsed words are still native typed paths.
A head merge uses the two actual native letters. A later merge uses
the same recursive tail and the parity of the actual first letter. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ}

def originalPrismWordAdjacentCollapsed31 (D : RawDG k g) (u : OriginalPrismWordAdjacentSlot31 k A) :
    Path k A :=
  originalPrismWordSignedPrefix31 g u.pre ++
    ((D.mul (parityX g u.left) u.right, u.sourceTag) :: u.post)

theorem originalPrismWordAdjacentCollapsed_value31 (D : RawDG k g) (F : Path k A → L k A)
    (u : OriginalPrismWordAdjacentSlot31 k A) :
    F (originalPrismWordAdjacentCollapsed31 D u) = originalPrismWordAdjacentValue31 D F u := rfl

end HigherReconstruction.Characteristic.DiagonalBar.Prism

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


theorem originalPrismNativeTypedPath_adjacentCensus31
    (M : Omission T b) (ad : Adapted T b) (t : k)
    {m i : Bool} {q : ℤ} {w : DiagonalBar.Prism.Path k (Index k T)}
    (h : OriginalPrismNativeTypedPath31 M t m i q w) :
    ∀ u ∈ originalPrismWordAdjacentSlots31 w,
      OriginalPrismNativeTypedPath31 M t m i (q + 1) (originalPrismWordAdjacentCollapsed31 (source ad) u) := by
  induction h with
  | nil i =>
    intro u hu
    simp [originalPrismWordAdjacentSlots31] at hu
  | cons i j m q w d a hTail ih =>
    intro u hu
    rw [originalPrismWordAdjacentSlots31, List.mem_append] at hu
    rcases hu with hHead | hLater
    · cases hTail with
      | nil j =>
        change u ∈ ([] : List (OriginalPrismWordAdjacentSlot31 k (Index k T))) at hHead
        simp at hHead
      | cons i₀ l₀ j₀ q₀ v e c hEnd =>
        change u ∈
            ([⟨[], MatrixBar.encode a, j₀, MatrixBar.encode c, l₀, v⟩] :
              List (OriginalPrismWordAdjacentSlot31 k (Index k T))) at hHead
        have hU : u = ⟨[], MatrixBar.encode a, j₀, MatrixBar.encode c, l₀, v⟩ :=
          List.mem_singleton.mp hHead
        subst u
        let ac : (M.reduced (time l₀ t) (time m t)).X (d + e) :=
          originalPrismNativeSignedMiddleProduct31 M d e l₀ j₀ m t a c
        have hAc : MatrixBar.encode ac =
            (source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a))
              (MatrixBar.encode c) :=
          originalPrismNativeSignedMiddleProduct_encode31 M ad d e l₀ j₀ m t a c
        have hMerged := OriginalPrismNativeTypedPath31.cons i₀ l₀ m q₀ v (d + e) ac hEnd
        rw [hAc] at hMerged
        have hGrade : (d + e - 1) + q₀ = ((d - 1) + ((e - 1) + q₀)) + 1 := by omega
        rw [hGrade] at hMerged
        exact hMerged
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hLater
      let a' : (M.reduced (time j t) (time m t)).X d := koszulSign k (d - 1) • a
      have hA : MatrixBar.encode a' = parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a) :=
        originalPrismNativeWordParityHead_encode31 M d j m t a
      have hMerged := OriginalPrismNativeTypedPath31.cons i j m (q + 1)
        (originalPrismWordAdjacentCollapsed31 (source ad) v) d a' (ih v hv)
      rw [hA] at hMerged
      have hGrade : (d - 1) + (q + 1) = ((d - 1) + q) + 1 := by omega
      rw [hGrade] at hMerged
      exact hMerged

#print axioms originalPrismWordAdjacentCollapsed31
#print axioms originalPrismWordAdjacentCollapsed_value31
#print axioms originalPrismNativeTypedPath_adjacentCensus31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
