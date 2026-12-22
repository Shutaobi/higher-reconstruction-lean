import HigherReconstruction.HHBarCharMatrixPath
import HigherReconstruction.HHBarCharPairCycle

/-! A genuine native head extends an already certified original raw
tail without changing its terminal source. Its parity-tagged version
comes from the very same native Hom, at the same degree and field t. -/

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

private theorem originalPrismNativeWordCons_headGrade31
    (M : Omission T b) (d : ℤ) (j m : Bool) (t : k)
    (a : (M.reduced (time j t) (time m t)).X d) :
    DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (d - 1) (MatrixBar.encode a) := by
  intro y hy
  change y.1 - 1 = d - 1
  exact congrArg (fun n : ℤ => n - 1) (MatrixBar.homogeneous a hy)

theorem originalPrismNativeWordParityHead_encode31
    (M : Omission T b) (d : ℤ) (j m : Bool) (t : k)
    (a : (M.reduced (time j t) (time m t)).X d) :
    MatrixBar.encode (koszulSign k (d - 1) • a) =
      parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a) := by
  let η := koszulSign k (d - 1)
  have hParity : decode k T (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a)) = η • a.val := by
    rw [parityX_grade (originalPrismNativeWordCons_headGrade31 M d j m t a), map_smul, MatrixBar.read_encode]
  apply MatrixBar.injective (k := k) (T := T)
  calc
    _ = (η • a).val := MatrixBar.read_encode _
    _ = η • a.val := rfl
    _ = _ := hParity.symm

theorem originalPrismNativeWordCons_grade_stop31
    (M : Omission T b) (d q : ℤ) (i j m : Bool) (t : k)
    (a : (M.reduced (time j t) (time m t)).X d)
    (w : DiagonalBar.Prism.Path k (Index k T)) (hStop : DiagonalBar.Prism.stop j w = i)
    (hW : DiagonalBar.Prism.tensor w ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) q) :
    DiagonalBar.Prism.stop m ((MatrixBar.encode a, j) :: w) = i ∧
      DiagonalBar.Prism.tensor ((MatrixBar.encode a, j) :: w) ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) ((d - 1) + q) := by
  constructor
  · exact hStop
  · rw [DiagonalBar.Prism.tensor_cons]
    exact BarTriangular.grade_mul
      (BarTriangular.letter_grade (originalPrismNativeWordCons_headGrade31 M d j m t a)) hW

theorem originalPrismNativeWordParityCons_grade_stop31
    (M : Omission T b) (d q : ℤ) (i j m : Bool) (t : k)
    (a : (M.reduced (time j t) (time m t)).X d)
    (w : DiagonalBar.Prism.Path k (Index k T)) (hStop : DiagonalBar.Prism.stop j w = i)
    (hW : DiagonalBar.Prism.tensor w ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) q) :
    DiagonalBar.Prism.stop m ((parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), j) :: w) = i ∧
      DiagonalBar.Prism.tensor ((parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a), j) :: w) ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) ((d - 1) + q) := by
  let a' : (M.reduced (time j t) (time m t)).X d := koszulSign k (d - 1) • a
  have hParity : MatrixBar.encode a' = parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a) :=
    originalPrismNativeWordParityHead_encode31 M d j m t a
  have h := originalPrismNativeWordCons_grade_stop31 M d q i j m t a' w hStop hW
  rw [hParity] at h
  exact h

#print axioms originalPrismNativeWordParityHead_encode31
#print axioms originalPrismNativeWordCons_grade_stop31
#print axioms originalPrismNativeWordParityCons_grade_stop31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
