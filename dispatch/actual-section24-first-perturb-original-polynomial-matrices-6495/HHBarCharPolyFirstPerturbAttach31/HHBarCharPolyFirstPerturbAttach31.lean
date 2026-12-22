import HigherReconstruction.HHBarCharCellSteps
import HigherReconstruction.HHBarCharPolyProduct

/-! The same off-diagonal attaching entry of the original first Perturb,
restricted to actual homogeneous polynomial coordinates. -/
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

/-- The degree-one entry into the shifted cell, whose underlying section has degree zero. -/
def originalFirstPerturbPolynomialAttach31 (M : Omission T b) (h : S ⊆ T) (n : ℤ)
    (hv : sectionP (1 : _root_.Polynomial k) v ∈ (base M h).gr 0) :
    polySpace k S n →ₗ[_root_.Polynomial k] polySpace k S (n + 1 - 1) :=
  let vP : polySpace k S 0 := ⟨sectionP (1 : _root_.Polynomial k) v, hv⟩
  (pmul S (show 0 + n = n + 1 - 1 by omega)) vP

theorem originalFirstPerturbPolynomialAttach_before_read31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (x : polySpace k S n) :
    (originalFirstPerturbPolynomialAttach31 M h n hP.2.1 x).val = hP.before.entry.f x.val :=
  rfl

theorem originalFirstPerturbPolynomialAttach_after_read31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (x : polySpace k S n) :
    (originalFirstPerturbPolynomialAttach31 M h n hP.2.1 x).val = hP.after.entry.f x.val :=
  rfl

#print axioms originalFirstPerturbPolynomialAttach31
#print axioms originalFirstPerturbPolynomialAttach_before_read31
#print axioms originalFirstPerturbPolynomialAttach_after_read31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
