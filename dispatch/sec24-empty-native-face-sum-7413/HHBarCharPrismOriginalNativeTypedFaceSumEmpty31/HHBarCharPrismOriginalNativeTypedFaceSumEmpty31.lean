import HigherReconstruction.HHBarCharPrismOriginalNativeTypedFaceSum31
import HigherReconstruction.HHBarCharPrismOriginalNativeTypedPath31
import HigherReconstruction.HHBarCharIndex

/-! The verified original native sum on the genuinely empty ordered
row is zero in that same fibre and grade. -/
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

theorem originalPrismNativeTypedFaceSum_eq_zero_of_nil31
    (M : Omission T b) (ad : Adapted T b) (p q : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j : Bool) (t : k) (rows : List (k × DiagonalBar.Prism.Path k (Index k T)))
    (hRows : ∀ u ∈ rows, OriginalPrismNativeTypedPath31 M t i j q u.2) (hNil : rows = []) :
    originalPrismNativeTypedFaceSum31 M ad p q z r i j t rows hRows = 0 := by
  subst rows
  let U : (M.reduced (time j t) (time i t)).X (q + p + 1) :=
    originalPrismNativeTypedFaceSum31 M ad p q z r i j t [] hRows
  have hEncode : MatrixBar.encode U = (0 : MatrixBar.L k T) :=
    originalPrismNativeTypedFaceSum_encode31 M ad p q z r i j t [] hRows
  have hVal : U.val = (0 : ordinary k I) := by
    calc
      U.val = decode k T (MatrixBar.encode U) := (MatrixBar.read_encode U).symm
      _ = decode k T (0 : MatrixBar.L k T) := congrArg (decode k T) hEncode
      _ = 0 := map_zero (decode k T)
  exact Subtype.ext hVal

#print axioms originalPrismNativeTypedFaceSum_eq_zero_of_nil31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
