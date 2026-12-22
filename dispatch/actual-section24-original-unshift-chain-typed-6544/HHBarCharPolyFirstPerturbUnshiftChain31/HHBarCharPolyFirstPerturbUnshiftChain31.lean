import HigherReconstruction.HHBarCharPolyFirstPerturbConeVectorRead31
import HigherReconstruction.HHBarCharPolyFirstPerturbUnshift31

/-! Pointwise polynomial chain law for the literal first Perturb unshift.
The proof only reads the two actual cone coordinates, with the old degree-zero
chain law in between. It does not define a bundled cone differential. -/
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

/-- On the same polynomial first-Perturb pair, the original inverse shear
commutes pointwise with the two-coordinate cone expression. -/
theorem originalFirstPerturbPolynomialUnshift_chain31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1)) :
    let z := originalFirstPerturbPolynomialUnshift31 M h n hP.1 (x, y)
    let w := (originalFirstPerturbPolynomialUpper31 M h (Twist.empty (base M h)) n x,
      originalFirstPerturbPolynomialAttach31 M h n hP.2.1 x +
        originalFirstPerturbPolynomialLower31 M h (Twist.empty (base M h)) n y)
    (originalFirstPerturbPolynomialUpper31 M h N n z.1,
      originalFirstPerturbPolynomialAttach31 M h n hP.2.1 z.1 +
        originalFirstPerturbPolynomialLower31 M h N n z.2) =
      originalFirstPerturbPolynomialUnshift31 M h (n + 1) hP.1 (w.1, w.2) := by
  intro z w
  let read : (polySpace k S (n + 1) × polySpace k S (n + 1 - 1)) →
      (k → ordinary k I) × (k → ordinary k I) := fun p => (p.1.val, p.2.val)
  have hinj : Function.Injective read := by
    intro p q hpq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hpq))
      (Subtype.ext (congrArg Prod.snd hpq))
  apply hinj
  have hz : (z.1.val, z.2.val) = hP.unshift (x.val, y.val) :=
    originalFirstPerturbPolynomialUnshift_read31 M h hP n x y
  have hw : (w.1.val, w.2.val) = hP.before.cone.d (x.val, y.val) :=
    originalFirstPerturbPolynomialCone_before_vector_read31 M h hP n x y
  calc
    _ = hP.after.cone.d (z.1.val, z.2.val) :=
      originalFirstPerturbPolynomialCone_after_vector_read31 M h hP n z.1 z.2
    _ = hP.after.cone.d (hP.unshift (x.val, y.val)) :=
      congrArg (fun p => hP.after.cone.d p) hz
    _ = hP.unshift (hP.before.cone.d (x.val, y.val)) := by
      have hc := hP.retract.r.chain (x.val, y.val)
      change hP.after.cone.d (hP.unshift (x.val, y.val)) =
        hP.unshift (hP.before.cone.d (x.val, y.val)) at hc
      exact hc
    _ = hP.unshift (w.1.val, w.2.val) :=
      (congrArg (fun p => hP.unshift p) hw).symm
    _ = _ := (originalFirstPerturbPolynomialUnshift_read31 M h hP (n + 1) w.1 w.2).symm

#print axioms originalFirstPerturbPolynomialUnshift_chain31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
