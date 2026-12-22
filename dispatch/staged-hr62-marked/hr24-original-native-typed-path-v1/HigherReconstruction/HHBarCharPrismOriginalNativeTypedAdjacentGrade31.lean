import HigherReconstruction.HHBarCharPrismOriginalNativeTypedPath31
import HigherReconstruction.HHBarCharPrismOriginalNativeTypedPathOperations31
import HigherReconstruction.HHBarCharPrismOriginalRawAdjacentEnumeration31
import HigherReconstruction.HHBarCharPrismOriginalNativeSignedMiddleEncode31

/-! Grade compatibility for one genuine adjacent cut from the checked
original list: the actual signed native product is re-encoded into
that very raw merge, under the original parity prefix. -/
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


theorem originalPrismNativeTypedPath_adjacentMergeGrade31
    (M : Omission T b) (ad : Adapted T b) (p q d e : ℤ)
    (s i j l : Bool) (t : k) (pre post : DiagonalBar.Prism.Path k (Index k T))
    (hPre : OriginalPrismNativeTypedPath31 M t s (DiagonalBar.Prism.stop s pre) p pre)
    (hPost : OriginalPrismNativeTypedPath31 M t i l q post)
    (a : (M.reduced (time j t) (time (DiagonalBar.Prism.stop s pre) t)).X d)
    (c : (M.reduced (time i t) (time j t)).X e) :
    let w := pre ++ ((MatrixBar.encode a, j) :: (MatrixBar.encode c, i) :: post)
    let pre' := originalPrismWordSignedPrefix31 (MatrixBar.g (k := k) (T := T)) pre
    let w' := pre' ++
      (((source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a)) (MatrixBar.encode c), i) :: post)
    let n := p + ((d - 1) + ((e - 1) + q))
    (⟨pre, MatrixBar.encode a, j, MatrixBar.encode c, i, post⟩ :
      OriginalPrismWordAdjacentSlot31 k (Index k T)) ∈ originalPrismWordAdjacentSlots31 w ∧
      (DiagonalBar.Prism.stop s w = l ∧
        DiagonalBar.Prism.tensor w ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) n) ∧
      (DiagonalBar.Prism.stop s w' = l ∧
        DiagonalBar.Prism.tensor w' ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) (n + 1)) := by
  intro w pre' w' n
  let m := DiagonalBar.Prism.stop s pre
  have hC := OriginalPrismNativeTypedPath31.cons l i j q post e c hPost
  have hA := OriginalPrismNativeTypedPath31.cons l j m ((e - 1) + q)
    ((MatrixBar.encode c, i) :: post) d a hC
  have hOrig : OriginalPrismNativeTypedPath31 M t s l n w :=
    originalPrismNativeTypedPath_append31 M t hPre hA
  let ac : (M.reduced (time i t) (time m t)).X (d + e) :=
    originalPrismNativeSignedMiddleProduct31 M d e i j m t a c
  have hAc : MatrixBar.encode ac =
      (source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a))
        (MatrixBar.encode c) :=
    originalPrismNativeSignedMiddleProduct_encode31 M ad d e i j m t a c
  have hTail := OriginalPrismNativeTypedPath31.cons l i m q post (d + e) ac hPost
  have hPre' : OriginalPrismNativeTypedPath31 M t s m p pre' :=
    originalPrismNativeTypedPath_parity31 M t hPre
  have hMerge : OriginalPrismNativeTypedPath31 M t s l (p + ((d + e - 1) + q)) w' := by
    have hFull := originalPrismNativeTypedPath_append31 M t hPre' hTail
    rw [hAc] at hFull
    exact hFull
  have hShift : p + ((d + e - 1) + q) = n + 1 := by
    change p + ((d + e - 1) + q) = p + ((d - 1) + ((e - 1) + q)) + 1
    omega
  rw [hShift] at hMerge
  exact ⟨originalPrismWordAdjacentSlots_mem31 pre post (MatrixBar.encode a) (MatrixBar.encode c) j i,
    originalPrismNativeTypedPath_grade_stop31 M t hOrig, originalPrismNativeTypedPath_grade_stop31 M t hMerge⟩

#print axioms originalPrismNativeTypedPath_adjacentMergeGrade31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
