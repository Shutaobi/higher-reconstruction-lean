import HigherReconstruction.HHBarCharPrismOriginalNativeWordCons31

/-! Actual original native arrows witness a tagged word, from its
target back to its source, at one fixed field fibre. The integral
index is the sum of the suspended input degrees. -/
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


inductive OriginalPrismNativeTypedPath31 (M : Omission T b) (t : k) :
    Bool → Bool → ℤ → DiagonalBar.Prism.Path k (Index k T) → Prop
  | nil (i : Bool) : OriginalPrismNativeTypedPath31 M t i i 0 []
  | cons (i j m : Bool) (q : ℤ) (w : DiagonalBar.Prism.Path k (Index k T)) (d : ℤ)
      (a : (M.reduced (time j t) (time m t)).X d)
      (h : OriginalPrismNativeTypedPath31 M t j i q w) :
      OriginalPrismNativeTypedPath31 M t m i ((d - 1) + q) ((MatrixBar.encode a, j) :: w)

theorem originalPrismNativeTypedPath_grade_stop31 (M : Omission T b) (t : k)
    {m i : Bool} {q : ℤ} {w : DiagonalBar.Prism.Path k (Index k T)}
    (h : OriginalPrismNativeTypedPath31 M t m i q w) :
    DiagonalBar.Prism.stop m w = i ∧
      DiagonalBar.Prism.tensor w ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) q := by
  induction h with
  | nil i =>
    exact ⟨rfl, word_grade (MatrixBar.g (k := k) (T := T)) []⟩
  | cons i j m q w d a _ ih =>
    exact originalPrismNativeWordCons_grade_stop31 M d q i j m t a w ih.1 ih.2

#print axioms OriginalPrismNativeTypedPath31
#print axioms originalPrismNativeTypedPath_grade_stop31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
