import HigherReconstruction.HHBarCharMatrixPath
import HigherReconstruction.HHBarCharBiGrade

/-! The actual pure original shear is homogeneous on the same native
field fibre. Its type is proved directly from the original W and
RawDG graded composition, not by evaluating or changing t. -/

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

def originalPrismNativeFibreShear31 (ad : Adapted T b)
    {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (q : ℤ) (i j : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time i t) (time j t)).X q) :
    ((deform ad hx hw).reduced (time i t) (time j t)).X (q + 1) := by
  let g₀ := MatrixBar.g (k := k) (T := T)
  let D₀ := source ad
  let W := twistOdd ad hx hw
  let a₀ := MatrixBar.encode a
  have ha : DiagonalBar.Grade g₀ (q - 1) a₀ := by
    intro y hy
    change y.1 - 1 = q - 1
    exact congrArg (fun n : ℤ => n - 1) (MatrixBar.homogeneous a hy)
  have hActive (b : Bool) : DiagonalBar.Grade g₀ 0 (W.active b) := by
    cases b with
    | false =>
        intro y hy
        change y ∈ (0 : MatrixBar.L k T).support at hy
        simp at hy
    | true => exact W.grade
  let L := D₀.mul (W.active j) a₀
  let R := D₀.mul (DiagonalBar.θ g₀ 1 a₀) (W.active i)
  have hL : DiagonalBar.Grade g₀ q L := by
    simpa only [show (0 : ℤ) + (q - 1) + 1 = q by omega] using
      DiagonalBar.graded_mul D₀ (hActive j) ha
  have hR : DiagonalBar.Grade g₀ q R := by
    simpa only [show (q - 1) + 0 + 1 = q by omega] using
      DiagonalBar.graded_mul D₀ (DiagonalBar.theta_preserves 1 ha) (hActive i)
  have hShear : DiagonalBar.Grade g₀ q (W.shear j i a₀) := by
    change DiagonalBar.Grade g₀ q (L - R)
    intro y hy
    by_cases hl : y ∈ L.support
    · exact hL y hl
    by_cases hr : y ∈ R.support
    · exact hR y hr
    have hn : (L - R) y ≠ 0 := Finsupp.mem_support_iff.mp hy
    exact (hn (by rw [Finsupp.sub_apply, Finsupp.notMem_support_iff.mp hl,
      Finsupp.notMem_support_iff.mp hr, sub_zero])).elim
  refine ⟨decode k T (W.shear j i a₀), ?_⟩
  change decode k T (W.shear j i a₀) ∈ good k T (q + 1)
  apply MatrixBar.decode_degree
  intro y hy
  have h := hShear y hy
  change y.1 - 1 = q at h
  omega

theorem originalPrismNativeFibreShear_encode31 (ad : Adapted T b)
    {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (q : ℤ) (i j : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time i t) (time j t)).X q) :
    MatrixBar.encode (originalPrismNativeFibreShear31 ad hx hw q i j t a) =
      (twistOdd ad hx hw).shear j i (MatrixBar.encode a) := by
  apply MatrixBar.injective (k := k) (T := T)
  exact MatrixBar.read_encode (originalPrismNativeFibreShear31 ad hx hw q i j t a)

#print axioms originalPrismNativeFibreShear31
#print axioms originalPrismNativeFibreShear_encode31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
