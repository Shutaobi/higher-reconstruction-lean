import HigherReconstruction.HHBarCharMatrixPath
import HigherReconstruction.HHBarCharPairCycle

/-! Read the given original Relative coefficient in the actual native
Hom when its original tagged word has the stated tensor degree.
The source vertex is literally the stop of that same word. -/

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

def originalPrismNativeHomogeneousWordCoeff31
    (M : Omission T b) (ad : Adapted T b) (p q : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i : Bool) (t : k) (w : DiagonalBar.Prism.Path k (Index k T))
    (hW : DiagonalBar.Prism.tensor w ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) q) :
    (M.reduced (time (DiagonalBar.Prism.stop i w) t) (time i t)).X (q + p + 1) := by
  let v := DiagonalBar.Prism.ev (z.co r) i w
  have hGrade : DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (q + p) v :=
    z.grade r i (DiagonalBar.Prism.labels w) hW
  refine ⟨decode k T v, ?_⟩
  change decode k T v ∈ good k T (q + p + 1)
  apply MatrixBar.decode_degree
  intro y hy
  have hy' := hGrade y hy
  change y.1 - 1 = q + p at hy'
  omega

theorem originalPrismNativeHomogeneousWordCoeff_value31
    (M : Omission T b) (ad : Adapted T b) (p q : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i : Bool) (t : k) (w : DiagonalBar.Prism.Path k (Index k T))
    (hW : DiagonalBar.Prism.tensor w ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) q) :
    (originalPrismNativeHomogeneousWordCoeff31 M ad p q z r i t w hW).val =
      decode k T (DiagonalBar.Prism.ev (z.co r) i w) := rfl

theorem originalPrismNativeHomogeneousWordCoeff_encode31
    (M : Omission T b) (ad : Adapted T b) (p q : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i : Bool) (t : k) (w : DiagonalBar.Prism.Path k (Index k T))
    (hW : DiagonalBar.Prism.tensor w ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) q) :
    MatrixBar.encode (originalPrismNativeHomogeneousWordCoeff31 M ad p q z r i t w hW) =
      DiagonalBar.Prism.ev (z.co r) i w := by
  apply MatrixBar.injective (k := k) (T := T)
  exact (MatrixBar.read_encode _).trans
    (originalPrismNativeHomogeneousWordCoeff_value31 M ad p q z r i t w hW)

#print axioms originalPrismNativeHomogeneousWordCoeff31
#print axioms originalPrismNativeHomogeneousWordCoeff_value31
#print axioms originalPrismNativeHomogeneousWordCoeff_encode31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
