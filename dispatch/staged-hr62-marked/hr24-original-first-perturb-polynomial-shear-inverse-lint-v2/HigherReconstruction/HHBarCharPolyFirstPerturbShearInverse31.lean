import HigherReconstruction.HHBarCharPolyFirstPerturbShear31
import HigherReconstruction.HHBarCharPolyFirstPerturbUnshift31

/-! The two original first-Perturb inverse equalities on the actual polynomial
graded pair. This is independent of the differential. -/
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
private theorem originalFirstPerturbPolynomialPair_read_injective31 (n : ℤ) :
    Function.Injective (fun z : polySpace k S n × polySpace k S (n - 1) =>
      (z.1.val, z.2.val)) := by
  intro z w hzw
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hzw))
    (Subtype.ext (congrArg Prod.snd hzw))

/-- Starting before perturbation, the original minus shear cancels the plus
unshift. This is the polynomial restriction of hP.retraction_id. -/
theorem originalFirstPerturbPolynomialShear_unshift31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1)) :
    let z := originalFirstPerturbPolynomialUnshift31 M h n hP.1 (x, y)
    originalFirstPerturbPolynomialShear31 M h n hP.1 (z.1, z.2) = (x, y) := by
  intro z
  apply originalFirstPerturbPolynomialPair_read_injective31 n
  have hz : (z.1.val, z.2.val) = hP.unshift (x.val, y.val) :=
    originalFirstPerturbPolynomialUnshift_read31 M h hP n x y
  calc
    _ = hP.shear.f (z.1.val, z.2.val) :=
      originalFirstPerturbPolynomialShear_read31 M h hP n z.1 z.2
    _ = hP.shear.f (hP.unshift (x.val, y.val)) := congrArg (fun p => hP.shear.f p) hz
    _ = _ := hP.retraction_id (x.val, y.val)

/-- Starting after perturbation, the original plus unshift cancels the minus
shear. This is the polynomial restriction of hP.section_id. -/
theorem originalFirstPerturbPolynomialUnshift_shear31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1)) :
    let z := originalFirstPerturbPolynomialShear31 M h n hP.1 (x, y)
    originalFirstPerturbPolynomialUnshift31 M h n hP.1 (z.1, z.2) = (x, y) := by
  intro z
  apply originalFirstPerturbPolynomialPair_read_injective31 n
  have hz : (z.1.val, z.2.val) = hP.shear.f (x.val, y.val) :=
    originalFirstPerturbPolynomialShear_read31 M h hP n x y
  calc
    _ = hP.unshift (z.1.val, z.2.val) :=
      originalFirstPerturbPolynomialUnshift_read31 M h hP n z.1 z.2
    _ = hP.unshift (hP.shear.f (x.val, y.val)) := congrArg (fun p => hP.unshift p) hz
    _ = _ := hP.section_id (x.val, y.val)

#print axioms originalFirstPerturbPolynomialShear_unshift31
#print axioms originalFirstPerturbPolynomialUnshift_shear31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
