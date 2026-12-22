import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAfterD31

/-! The same original mixed shear, with its graded coefficient and its
pair construction separated from all polynomial comparison. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe r₀ x₀ y₀

private def literalJetPairShearMap31
    {R : Type r₀} {X : Type x₀} {Y : Type y₀} [Semiring R] [AddCommMonoid X] [AddCommMonoid Y]
    [Module R X] [Module R Y] (A : Y →ₗ[R] X) : X × Y →ₗ[R] X × Y :=
  let f : X × Y →ₗ[R] X := LinearMap.fst R X Y
  let g : X × Y →ₗ[R] Y := LinearMap.snd R X Y
  (f + A.comp g).prod g

private theorem literalJetPairShearMap_apply31
    {R : Type r₀} {X : Type x₀} {Y : Type y₀} [Semiring R] [AddCommMonoid X] [AddCommMonoid Y]
    [Module R X] [Module R Y] (A : Y →ₗ[R] X) (z : X × Y) :
    literalJetPairShearMap31 A z = (z.1 + A z.2, z.2) := rfl

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I} {u v : End k I}

def originalFirstPerturbLiteralJetMixedShearCoeff31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) : M.literalPolyJetHomTerm31 S h false false J 1 :=
  M.literalPolyJetReduce31 S h false false J 1
    ⟨-(sectionP (_root_.Polynomial.X : _root_.Polynomial k) u), ((base M h).gr 1).neg_mem hP.1⟩

/-- The original after-to-before graded map, with the left-entry type
fixed before assembling the two product projections. -/
def originalFirstPerturbLiteralJetMixedShear31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) :
    originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n →ₗ[RelativeJetRing k J]
      originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n :=
  let A : M.literalPolyJetHomTerm31 S h i false J (n - 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J n :=
    M.literalPolyJetPMul31 S h i false false J (show 1 + (n - 1) = n by omega)
      (originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J)
  literalJetPairShearMap31 A

theorem originalFirstPerturbLiteralJetMixedShear_apply31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) (z : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n) :
    originalFirstPerturbLiteralJetMixedShear31 M h hP i J n z =
      (z.1 + M.literalPolyJetPMul31 S h i false false J (show 1 + (n - 1) = n by omega)
        (originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J) z.2, z.2) :=
  literalJetPairShearMap_apply31
    (M.literalPolyJetPMul31 S h i false false J (show 1 + (n - 1) = n by omega)
      (originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J)) z

#print axioms originalFirstPerturbLiteralJetMixedShearCoeff31
#print axioms originalFirstPerturbLiteralJetMixedShear31
#print axioms originalFirstPerturbLiteralJetMixedShear_apply31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
