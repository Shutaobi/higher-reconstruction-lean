import HigherReconstruction.HHBarCharCellSteps
import HigherReconstruction.HHBarCharPolyProduct

/-! The upper diagonal of the original first Perturb cone differential
on actual polynomial degrees n and n+1. The lower shifted block is separate. -/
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

/-- The original base differential plus left multiplication by this same twist. -/
def originalFirstPerturbPolynomialUpper31 (M : Omission T b) (h : S ⊆ T)
    (W : Twist (base M h)) (n : ℤ) :
    polySpace k S n →ₗ[_root_.Polynomial k] polySpace k S (n + 1) :=
  let d₀ : polySpace k S n →ₗ[_root_.Polynomial k] polySpace k S (n + 1) :=
    (M.morphisms false false S h).d n
  let wP : polySpace k S 1 := ⟨W.w, W.grade⟩
  d₀ + (pmul S (show 1 + n = n + 1 by omega)) wP

theorem originalFirstPerturbPolynomialUpper_read31 (M : Omission T b) (h : S ⊆ T)
    (W : Twist (base M h)) (n : ℤ) (x : polySpace k S n) :
    (originalFirstPerturbPolynomialUpper31 M h W n x).val = W.diff x.val :=
  rfl

theorem originalFirstPerturbPolynomialUpper_before_read31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1)) :
    (originalFirstPerturbPolynomialUpper31 M h (Twist.empty (base M h)) n x).val =
      (hP.before.cone.d (x.val, y.val)).1 :=
  originalFirstPerturbPolynomialUpper_read31 M h (Twist.empty (base M h)) n x

theorem originalFirstPerturbPolynomialUpper_after_read31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1)) :
    (originalFirstPerturbPolynomialUpper31 M h N n x).val =
      (hP.after.cone.d (x.val, y.val)).1 :=
  originalFirstPerturbPolynomialUpper_read31 M h N n x

#print axioms originalFirstPerturbPolynomialUpper_read31
#print axioms originalFirstPerturbPolynomialUpper_before_read31
#print axioms originalFirstPerturbPolynomialUpper_after_read31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
