import HigherReconstruction.HHBarCharPolyFirstPerturbAfterRightValues31
import HigherReconstruction.HHBarCharPolyRepresentativeRightLeibniz31

/-! The exact polynomial representative law for the original after cone,
using its typed pointwise value and the abstract additive transfer. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.Envelope (Twist sign representativeRightLeibnizTransfer31)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I} {u v : End k I}

theorem originalFirstPerturbPolynomialCone_after_right_leibniz31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n m : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1))
    (c : polySpace k S m) :
    originalFirstPerturbPolynomialAfterValue31 M h hP (n + m)
      (originalFirstPerturbPolynomialRightValue31 S n m (n + m) rfl (x, y) c) =
    originalFirstPerturbPolynomialRightValue31 S (n + 1) m (n + m + 1) (by omega)
      (originalFirstPerturbPolynomialAfterValue31 M h hP n (x, y)) c +
    sign n (originalFirstPerturbPolynomialRightValue31 S n (m + 1) (n + m + 1) (by omega)
      (x, y) ((M.morphisms false false S h).d m c)) := by
  let z : originalFirstPerturbPolynomialPair31 (k := k) S n := (x, y)
  letI : AddCommGroup (originalFirstPerturbPolynomialPair31 (k := k) S (n + m + 1)) :=
    inferInstanceAs (AddCommGroup
      (polySpace k S (n + m + 1) × polySpace k S (n + m + 1 - 1)))
  let read := originalFirstPerturbPolynomialPairRead31 (k := k) S (n + m + 1)
  have hread : Function.Injective read :=
    originalFirstPerturbPolynomialPairRead_injective31 (k := k) S (n + m + 1)
  refine representativeRightLeibnizTransfer31
    (V := originalFirstPerturbPolynomialPair31 (k := k) S (n + m + 1))
    read hread n ?_ ?_ ?_
    (originalFirstPerturbPolynomialAfterRaw_right_leibniz31 M h hP n m x y c)
  · exact (originalFirstPerturbPolynomialAfterValue_read31 M h hP (n + m)
      (originalFirstPerturbPolynomialRightValue31 S n m (n + m) rfl z c)).trans
      (congrArg (fun p => hP.after.cone.d p)
        (originalFirstPerturbPolynomialRightValue_read31 S n m (n + m) rfl z c))
  · exact (originalFirstPerturbPolynomialRightValue_read31 S (n + 1) m (n + m + 1) (by omega)
      (originalFirstPerturbPolynomialAfterValue31 M h hP n z) c).trans
      (congrArg (fun p : (k → ordinary k I) × (k → ordinary k I) =>
        (p.1 * c.val, p.2 * c.val)) (originalFirstPerturbPolynomialAfterValue_read31 M h hP n z))
  · exact originalFirstPerturbPolynomialRightValue_read31 S n (m + 1) (n + m + 1) (by omega)
      z ((M.morphisms false false S h).d m c)

#print axioms originalFirstPerturbPolynomialCone_after_right_leibniz31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
