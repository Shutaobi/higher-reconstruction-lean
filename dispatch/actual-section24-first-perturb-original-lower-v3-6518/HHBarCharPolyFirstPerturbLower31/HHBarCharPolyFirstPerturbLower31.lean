import HigherReconstruction.HHBarCharCellSteps
import HigherReconstruction.HHBarCharPolyProduct
import HigherReconstruction.HHBarCharPolyCellPointwiseNeg31

/-! The genuine negative shifted diagonal of the first original Perturb
cone, at underlying degrees n−1 and n+1−1. The attachment is not included. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.Envelope (Twist pointwiseLinearNeg31)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I} {u v : End k I}

private def originalFirstPerturbPolynomialRegrade31 (S : Finset I) {p q : ℤ} (e : p = q) :
    polySpace k S p →ₗ[_root_.Polynomial k] polySpace k S q :=
  by
    subst q
    exact LinearMap.id

omit [CharZero k] in
private theorem originalFirstPerturbPolynomialRegrade_val31 (S : Finset I) {p q : ℤ}
    (e : p = q) (x : polySpace k S p) :
    (originalFirstPerturbPolynomialRegrade31 S e x).val = x.val := by
  subst q
  rfl

def originalFirstPerturbPolynomialLower31 (M : Omission T b) (h : S ⊆ T)
    (W : Twist (base M h)) (n : ℤ) :
    polySpace k S (n - 1) →ₗ[_root_.Polynomial k] polySpace k S (n + 1 - 1) :=
  let d₀ : polySpace k S (n - 1) →ₗ[_root_.Polynomial k] polySpace k S (n - 1 + 1) :=
    (M.morphisms false false S h).d (n - 1)
  let wP : polySpace k S 1 := ⟨W.w, W.grade⟩
  let dW : polySpace k S (n - 1) →ₗ[_root_.Polynomial k] polySpace k S (n - 1 + 1) :=
    d₀ + (pmul S (show 1 + (n - 1) = n - 1 + 1 by omega)) wP
  let negDW : polySpace k S (n - 1) →ₗ[_root_.Polynomial k] polySpace k S (n - 1 + 1) :=
    pointwiseLinearNeg31 (R := _root_.Polynomial k)
      (A := ↥(polySpace k S (n - 1))) (B := ↥(polySpace k S (n - 1 + 1))) dW
  (originalFirstPerturbPolynomialRegrade31 S (show n - 1 + 1 = n + 1 - 1 by omega)).comp negDW

theorem originalFirstPerturbPolynomialLower_read31 (M : Omission T b) (h : S ⊆ T)
    (W : Twist (base M h)) (n : ℤ) (y : polySpace k S (n - 1)) :
    (originalFirstPerturbPolynomialLower31 M h W n y).val = -(W.diff y.val) := by
  unfold originalFirstPerturbPolynomialLower31
  exact originalFirstPerturbPolynomialRegrade_val31 S _ _

theorem originalFirstPerturbPolynomialLower_before_read31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (y : polySpace k S (n - 1)) :
    (originalFirstPerturbPolynomialLower31 M h (Twist.empty (base M h)) n y).val =
      (hP.before.cone.d ((0 : k → ordinary k I), y.val)).2 := by
  refine (originalFirstPerturbPolynomialLower_read31 M h (Twist.empty (base M h)) n y).trans ?_
  change _ = hP.before.v * (0 : k → ordinary k I) + -((Twist.empty (base M h)).diff y.val)
  rw [mul_zero, zero_add]

theorem originalFirstPerturbPolynomialLower_after_read31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (y : polySpace k S (n - 1)) :
    (originalFirstPerturbPolynomialLower31 M h N n y).val =
      (hP.after.cone.d ((0 : k → ordinary k I), y.val)).2 := by
  refine (originalFirstPerturbPolynomialLower_read31 M h N n y).trans ?_
  change _ = hP.after.v * (0 : k → ordinary k I) + -(N.diff y.val)
  rw [mul_zero, zero_add]

#print axioms originalFirstPerturbPolynomialLower_read31
#print axioms originalFirstPerturbPolynomialLower_before_read31
#print axioms originalFirstPerturbPolynomialLower_after_read31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
