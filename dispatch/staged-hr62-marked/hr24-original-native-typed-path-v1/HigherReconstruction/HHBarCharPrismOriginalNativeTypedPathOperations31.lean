import HigherReconstruction.HHBarCharPrismOriginalNativeTypedPath31
import HigherReconstruction.HHBarCharPrismOriginalNativeWordCons31
import HigherReconstruction.HHBarCharPrismOriginalWordParitySlotLinear31

/-! Splicing and applying the actual ordered parity prefix do not
discard the native arrow witnesses or change any vertex. -/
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


theorem originalPrismNativeTypedPath_append31 (M : Omission T b) (t : k)
    {m j : Bool} {p : ℤ} {w : DiagonalBar.Prism.Path k (Index k T)}
    (hw : OriginalPrismNativeTypedPath31 M t m j p w) :
    ∀ {i : Bool} {q : ℤ} {v : DiagonalBar.Prism.Path k (Index k T)},
      OriginalPrismNativeTypedPath31 M t j i q v →
        OriginalPrismNativeTypedPath31 M t m i (p + q) (w ++ v) := by
  induction hw with
  | nil j =>
    intro i q v hv
    simpa only [zero_add, List.nil_append] using hv
  | cons j l m p w d a _ ih =>
    intro i q v hv
    have h := OriginalPrismNativeTypedPath31.cons i l m (p + q) (w ++ v) d a (ih hv)
    simpa only [List.cons_append, add_assoc] using h

theorem originalPrismNativeTypedPath_parity31 (M : Omission T b) (t : k)
    {m i : Bool} {q : ℤ} {w : DiagonalBar.Prism.Path k (Index k T)}
    (hw : OriginalPrismNativeTypedPath31 M t m i q w) :
    OriginalPrismNativeTypedPath31 M t m i q
      (originalPrismWordSignedPrefix31 (MatrixBar.g (k := k) (T := T)) w) := by
  induction hw with
  | nil i => exact OriginalPrismNativeTypedPath31.nil i
  | cons i j m q w d a _ ih =>
    let a' : (M.reduced (time j t) (time m t)).X d := koszulSign k (d - 1) • a
    have hA : MatrixBar.encode a' =
        parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a) :=
      originalPrismNativeWordParityHead_encode31 M d j m t a
    have h := OriginalPrismNativeTypedPath31.cons i j m q
      (originalPrismWordSignedPrefix31 (MatrixBar.g (k := k) (T := T)) w) d a' ih
    rw [hA] at h
    exact h

#print axioms originalPrismNativeTypedPath_append31
#print axioms originalPrismNativeTypedPath_parity31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
