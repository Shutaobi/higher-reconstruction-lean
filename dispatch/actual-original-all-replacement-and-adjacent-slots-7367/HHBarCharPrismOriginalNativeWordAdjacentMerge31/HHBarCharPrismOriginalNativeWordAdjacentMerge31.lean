import HigherReconstruction.HHBarCharPrismOriginalWordParitySlotLinear31
import HigherReconstruction.HHBarCharPrismOriginalNativeSignedMiddleEncode31

/-! One designated constant adjacent merge under the actual ordered
parity prefix. This is the same native product at the same field t,
with the middle tag removed and the suffix untouched. -/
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


theorem originalPrismNativeWordAdjacentMerge_read31
    (M : Omission T b) (ad : Adapted T b) (p d e : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j s : Bool) (t : k)
    (pre post : DiagonalBar.Prism.Path k (Index k T))
    (a : (M.reduced (time j t) (time (DiagonalBar.Prism.stop s pre) t)).X d)
    (c : (M.reduced (time i t) (time j t)).X e) :
    let m := DiagonalBar.Prism.stop s pre
    let ac : (M.reduced (time i t) (time m t)).X (d + e) :=
      originalPrismNativeSignedMiddleProduct31 M d e i j m t a c
    let pre' := originalPrismWordSignedPrefix31 (MatrixBar.g (k := k) (T := T)) pre
    let w' := pre' ++ ((MatrixBar.encode ac, i) :: post)
    DiagonalBar.Prism.stop s pre' = m ∧
      DiagonalBar.Prism.stop s w' = DiagonalBar.Prism.stop i post ∧
      DiagonalBar.Prism.ev (z.co r) s (pre' ++
        (((source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a))
          (MatrixBar.encode c), i) :: post)) =
        DiagonalBar.Prism.ev (z.co r) s w' := by
  intro m ac pre' w'
  refine ⟨originalPrismWordSignedPrefix_stop31 (MatrixBar.g (k := k) (T := T)) s pre, ?_, ?_⟩
  · exact (originalPrismWord_stop_append31 s pre' ((MatrixBar.encode ac, i) :: post)).trans rfl
  · have hAc : MatrixBar.encode ac =
        (source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a))
          (MatrixBar.encode c) :=
      originalPrismNativeSignedMiddleProduct_encode31 M ad d e i j m t a c
    exact (congrArg (fun v => DiagonalBar.Prism.ev (z.co r) s (pre' ++ ((v, i) :: post))) hAc).symm

#print axioms originalPrismNativeWordAdjacentMerge_read31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
