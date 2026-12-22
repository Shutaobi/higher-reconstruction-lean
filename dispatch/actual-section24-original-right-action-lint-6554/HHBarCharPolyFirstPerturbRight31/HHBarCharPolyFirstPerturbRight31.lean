import HigherReconstruction.HHBarCharPolyFirstPerturbShear31
import HigherReconstruction.HHBarCharPolyFirstPerturbUnshift31

/-! The original first-Perturb maps respect the genuine graded polynomial
right action. The shifted coordinate retains its action; only its degree is
reindexed. Nothing here descends a scalar quotient. -/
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

omit [CharZero k] in
private theorem firstPerturbPolynomialRight_read_injective31 (n : ℤ) :
    Function.Injective (fun z : polySpace k S n × polySpace k S (n - 1) =>
      (z.1.val, z.2.val)) := by
  intro z w hzw
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hzw))
    (Subtype.ext (congrArg Prod.snd hzw))

theorem originalFirstPerturbPolynomialUnshift_right31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n m : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1))
    (c : polySpace k S m) :
    let z := originalFirstPerturbPolynomialUnshift31 M h n hP.1 (x, y)
    originalFirstPerturbPolynomialUnshift31 M h (n + m) hP.1
      (pmul S rfl x c, pmul S (show (n - 1) + m = n + m - 1 by omega) y c) =
      (pmul S rfl z.1 c, pmul S (show (n - 1) + m = n + m - 1 by omega) z.2 c) := by
  intro z
  apply firstPerturbPolynomialRight_read_injective31 (n + m)
  have hz : (z.1.val, z.2.val) = hP.unshift (x.val, y.val) :=
    originalFirstPerturbPolynomialUnshift_read31 M h hP n x y
  have hr := map_smul hP.unshift (MulOpposite.op c.val) (x.val, y.val)
  change hP.unshift (x.val * c.val, y.val * c.val) =
    ((hP.unshift (x.val, y.val)).1 * c.val, (hP.unshift (x.val, y.val)).2 * c.val) at hr
  calc
    _ = hP.unshift (x.val * c.val, y.val * c.val) :=
      originalFirstPerturbPolynomialUnshift_read31 M h hP (n + m)
        (pmul S rfl x c) (pmul S (show (n - 1) + m = n + m - 1 by omega) y c)
    _ = _ := hr.trans (congrArg
      (fun p : (k → ordinary k I) × (k → ordinary k I) => (p.1 * c.val, p.2 * c.val))
      hz).symm

theorem originalFirstPerturbPolynomialShear_right31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n m : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1))
    (c : polySpace k S m) :
    let z := originalFirstPerturbPolynomialShear31 M h n hP.1 (x, y)
    originalFirstPerturbPolynomialShear31 M h (n + m) hP.1
      (pmul S rfl x c, pmul S (show (n - 1) + m = n + m - 1 by omega) y c) =
      (pmul S rfl z.1 c, pmul S (show (n - 1) + m = n + m - 1 by omega) z.2 c) := by
  intro z
  apply firstPerturbPolynomialRight_read_injective31 (n + m)
  have hz : (z.1.val, z.2.val) = hP.shear.f (x.val, y.val) :=
    originalFirstPerturbPolynomialShear_read31 M h hP n x y
  have hr := map_smul hP.shear.f (MulOpposite.op c.val) (x.val, y.val)
  change hP.shear.f (x.val * c.val, y.val * c.val) =
    ((hP.shear.f (x.val, y.val)).1 * c.val, (hP.shear.f (x.val, y.val)).2 * c.val) at hr
  calc
    _ = hP.shear.f (x.val * c.val, y.val * c.val) :=
      originalFirstPerturbPolynomialShear_read31 M h hP (n + m)
        (pmul S rfl x c) (pmul S (show (n - 1) + m = n + m - 1 by omega) y c)
    _ = _ := hr.trans (congrArg
      (fun p : (k → ordinary k I) × (k → ordinary k I) => (p.1 * c.val, p.2 * c.val))
      hz).symm

#print axioms originalFirstPerturbPolynomialUnshift_right31
#print axioms originalFirstPerturbPolynomialShear_right31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
