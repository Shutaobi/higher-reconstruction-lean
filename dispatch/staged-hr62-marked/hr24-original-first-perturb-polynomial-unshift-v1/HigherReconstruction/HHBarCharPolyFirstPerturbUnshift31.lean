import HigherReconstruction.HHBarCharCellSteps
import HigherReconstruction.HHBarCharPolyProduct

/-! The original inverse first Perturb shear restricted to its two actual
polynomial homogeneous coordinates. No assertion about the full cell hull. -/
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

def originalFirstPerturbPolynomialUnshift31 (M : Omission T b) (h : S ⊆ T) (n : ℤ)
    (ha : sectionP (_root_.Polynomial.X : _root_.Polynomial k) u ∈ (base M h).gr 1) :
    (polySpace k S n × polySpace k S (n - 1)) →ₗ[_root_.Polynomial k]
      (polySpace k S n × polySpace k S (n - 1)) :=
  let aP : polySpace k S 1 :=
    ⟨sectionP (_root_.Polynomial.X : _root_.Polynomial k) u, ha⟩
  let fst := LinearMap.fst (_root_.Polynomial k) (polySpace k S n) (polySpace k S (n - 1))
  let snd := LinearMap.snd (_root_.Polynomial k) (polySpace k S n) (polySpace k S (n - 1))
  (fst + ((pmul S (show 1 + (n - 1) = n by omega)) aP).comp snd).prod snd

/-- This is the literal old unshift from before to after, using the original
polynomial coefficient and its original degree-one witness. -/
theorem originalFirstPerturbPolynomialUnshift_read31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1)) :
    (((originalFirstPerturbPolynomialUnshift31 M h n hP.1) (x, y)).1.val,
      ((originalFirstPerturbPolynomialUnshift31 M h n hP.1) (x, y)).2.val) =
      hP.unshift (x.val, y.val) :=
  rfl

#print axioms originalFirstPerturbPolynomialUnshift31
#print axioms originalFirstPerturbPolynomialUnshift_read31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
