import HigherReconstruction.HHBarCharMatrixPath

/-! Re-encode the actual native fibre differential, with the same original D and W, without changing object labels. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism
open scoped BigOperators

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}


/-- The actual native input differential, read under the original
injective encode/decode, on the literal i→j field fibre. -/
theorem originalPrismSingletonNativeInput_encodeD31 (ad : Adapted T b)
    {u₀ : End k I} (hu : u₀ ∈ Point.E (omitted0 k T) 3) (hd : wt 1 u₀)
    (q : ℤ) (i j : Bool) (t : k)
    (x : ((deform ad hu hd).reduced (time i t) (time j t)).X q) :
    let M := deform ad hu hd
    let C := M.reduced (time i t) (time j t)
    let a := MatrixBar.encode x
    MatrixBar.encode (C.d q x) =
      (source ad).d a + t • (twistOdd ad hu hd).shear j i a := by
  intro M C a
  have hGrade : DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (q - 1) a := by
    intro y hy
    change y.1 - 1 = q - 1
    exact congrArg (fun n : ℤ => n - 1) (MatrixBar.homogeneous x hy)
  have hX : decode k T a = x.val := MatrixBar.read_encode x
  have hRead : M.df (time i t) (time j t) (decode k T a) =
      decode k T ((source ad).d a + t • (twistOdd ad hu hd).shear j i a) :=
    MatrixBar.differential ad hu hd i j t hGrade
  apply (MatrixBar.injective (k := k) (T := T))
  calc
    _ = (C.d q x).val := MatrixBar.read_encode (C.d q x)
    _ = M.df (time i t) (time j t) x.val := rfl
    _ = M.df (time i t) (time j t) (decode k T a) :=
      congrArg (fun y : ordinary k I => M.df (time i t) (time j t) y) hX.symm
    _ = _ := hRead

#print axioms originalPrismSingletonNativeInput_encodeD31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
