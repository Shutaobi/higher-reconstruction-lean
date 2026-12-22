import HigherReconstruction.HHBarCharPolyFirstPerturbUpper31
import HigherReconstruction.HHBarCharPolyFirstPerturbAttach31
import HigherReconstruction.HHBarCharPolyFirstPerturbLower31

/-! The original cone's two raw coordinate reads at arbitrary polynomial
inputs. This does not define a combined polynomial differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I} {u v : End k I}

theorem originalFirstPerturbPolynomialCone_before_vector_read31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1)) :
    ((originalFirstPerturbPolynomialUpper31 M h (Twist.empty (base M h)) n x).val,
      (originalFirstPerturbPolynomialAttach31 M h n hP.2.1 x).val +
      (originalFirstPerturbPolynomialLower31 M h (Twist.empty (base M h)) n y).val) =
      hP.before.cone.d (x.val, y.val) := by
  refine Prod.ext (originalFirstPerturbPolynomialUpper_before_read31 M h hP n x y) ?_
  change _ = hP.before.entry.f x.val + -((Twist.empty (base M h)).diff y.val)
  rw [originalFirstPerturbPolynomialAttach_before_read31 M h hP n x,
    originalFirstPerturbPolynomialLower_read31 M h (Twist.empty (base M h)) n y]

theorem originalFirstPerturbPolynomialCone_after_vector_read31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1)) :
    ((originalFirstPerturbPolynomialUpper31 M h N n x).val,
      (originalFirstPerturbPolynomialAttach31 M h n hP.2.1 x).val +
      (originalFirstPerturbPolynomialLower31 M h N n y).val) =
      hP.after.cone.d (x.val, y.val) := by
  refine Prod.ext (originalFirstPerturbPolynomialUpper_after_read31 M h hP n x y) ?_
  change _ = hP.after.entry.f x.val + -(N.diff y.val)
  rw [originalFirstPerturbPolynomialAttach_after_read31 M h hP n x,
    originalFirstPerturbPolynomialLower_read31 M h N n y]

#print axioms originalFirstPerturbPolynomialCone_before_vector_read31
#print axioms originalFirstPerturbPolynomialCone_after_vector_read31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
