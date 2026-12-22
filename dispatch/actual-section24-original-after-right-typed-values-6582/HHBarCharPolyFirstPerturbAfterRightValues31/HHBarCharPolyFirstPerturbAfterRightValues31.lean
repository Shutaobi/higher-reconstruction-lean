import HigherReconstruction.HHBarCharPolyFirstPerturbConeVectorRead31

/-! Named pointwise shapes for the original first-Perturb after cone.
These are not bundled differentials or right dg cells. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.Envelope (Twist sign)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I} {u v : End k I}

omit [CharZero k] in
abbrev originalFirstPerturbPolynomialPair31 (S : Finset I) (n : ℤ) :=
  polySpace k S n × polySpace k S (n - 1)

omit [CharZero k] in
def originalFirstPerturbPolynomialPairRead31 (S : Finset I) (n : ℤ) :
    originalFirstPerturbPolynomialPair31 (k := k) S n →+
      ((k → ordinary k I) × (k → ordinary k I)) where
  toFun z := (z.1.val, z.2.val)
  map_zero' := Prod.ext rfl rfl
  map_add' _ _ := Prod.ext rfl rfl

omit [CharZero k] in
theorem originalFirstPerturbPolynomialPairRead_injective31 (S : Finset I) (n : ℤ) :
    Function.Injective (originalFirstPerturbPolynomialPairRead31 (k := k) S n) := by
  intro z w eq
  exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))

omit [CharZero k] in
def originalFirstPerturbPolynomialRightValue31 (S : Finset I) (n m p : ℤ) (e : n + m = p)
    (z : originalFirstPerturbPolynomialPair31 (k := k) S n) (c : polySpace k S m) :
    originalFirstPerturbPolynomialPair31 (k := k) S p :=
  (pmul S e z.1 c, pmul S (show (n - 1) + m = p - 1 by omega) z.2 c)

omit [CharZero k] in
theorem originalFirstPerturbPolynomialRightValue_read31 (S : Finset I) (n m p : ℤ)
    (e : n + m = p)
    (z : originalFirstPerturbPolynomialPair31 (k := k) S n) (c : polySpace k S m) :
    originalFirstPerturbPolynomialPairRead31 (k := k) S p
      (originalFirstPerturbPolynomialRightValue31 S n m p e z c) =
      (z.1.val * c.val, z.2.val * c.val) := rfl

def originalFirstPerturbPolynomialAfterValue31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (z : originalFirstPerturbPolynomialPair31 (k := k) S n) :
    originalFirstPerturbPolynomialPair31 (k := k) S (n + 1) :=
  (originalFirstPerturbPolynomialUpper31 M h N n z.1,
    originalFirstPerturbPolynomialAttach31 M h n hP.2.1 z.1 +
      originalFirstPerturbPolynomialLower31 M h N n z.2)

theorem originalFirstPerturbPolynomialAfterValue_read31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (z : originalFirstPerturbPolynomialPair31 (k := k) S n) :
    originalFirstPerturbPolynomialPairRead31 (k := k) S (n + 1)
      (originalFirstPerturbPolynomialAfterValue31 M h hP n z) =
      hP.after.cone.d (z.1.val, z.2.val) :=
  originalFirstPerturbPolynomialCone_after_vector_read31 M h hP n z.1 z.2

theorem originalFirstPerturbPolynomialAfterRaw_right_leibniz31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n m : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1))
    (c : polySpace k S m) :
    hP.after.cone.d (x.val * c.val, y.val * c.val) =
    ((hP.after.cone.d (x.val, y.val)).1 * c.val, (hP.after.cone.d (x.val, y.val)).2 * c.val) +
      sign n (x.val * ((M.morphisms false false S h).d m c).val,
        y.val * ((M.morphisms false false S h).d m c).val) := by
  have hmem : (x.val, y.val) ∈ hP.after.cone.gr n := ⟨x.property, y.property⟩
  exact hP.after.cone.leibniz (n := n) hmem c.val

#print axioms originalFirstPerturbPolynomialPairRead_injective31
#print axioms originalFirstPerturbPolynomialRightValue_read31
#print axioms originalFirstPerturbPolynomialAfterValue_read31
#print axioms originalFirstPerturbPolynomialAfterRaw_right_leibniz31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
