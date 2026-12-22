import HigherReconstruction.HHBarCharPolyFirstPerturbAttach31
import HigherReconstruction.HHBarCharPolyJetAssoc31

/-! The actual degree-one attaching entry into the negative shift is induced
by the same degree-zero left coefficient on each incoming original color.
Only this entry is compared; no mixed after differential is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I} {u v : End k I}

private def originalFirstPerturbLiteralJetAttachCoeff31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) : M.literalPolyJetHomTerm31 S h false false J 0 :=
  M.literalPolyJetReduce31 S h false false J 0
    ⟨sectionP (1 : _root_.Polynomial k) v, hP.2.1⟩

/-- The same left coefficient gives the attaching entry on Hom(i,false),
regardless of the incoming color i. -/
def originalFirstPerturbLiteralJetMixedAttach31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) :
    M.literalPolyJetHomTerm31 S h i false J n →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1) :=
  M.literalPolyJetPMul31 S h i false false J
    (show 0 + n = n + 1 - 1 by omega)
    (originalFirstPerturbLiteralJetAttachCoeff31 M h hP J)

theorem originalFirstPerturbLiteralJetMixedAttach_reduce31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) (x : (M.morphisms i false S h).X n) :
    originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n
        (M.literalPolyJetReduce31 S h i false J n x) =
      M.literalPolyJetReduce31 S h i false J (n + 1 - 1)
        (originalFirstPerturbPolynomialAttach31 M h n hP.2.1 x) :=
  M.literalPolyJetPMul_mk31 S h i false false J
    (show 0 + n = n + 1 - 1 by omega)
    (⟨sectionP (1 : _root_.Polynomial k) v, hP.2.1⟩ : polySpace k S 0) x

/-- The attached left coefficient commutes with every genuine homogeneous
right arrow i → j, not merely with an endomorphism of false. -/
theorem originalFirstPerturbLiteralJetMixedAttach_right31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i j : Bool) (J : ℕ) (n m : ℤ)
    (x : M.literalPolyJetHomTerm31 S h j false J n)
    (c : M.literalPolyJetHomTerm31 S h i j J m) :
    originalFirstPerturbLiteralJetMixedAttach31 M h hP i J (n + m)
        (M.literalPolyJetPMul31 S h i j false J rfl x c) =
      M.literalPolyJetPMul31 S h i j false J
        (show (n + 1 - 1) + m = n + m + 1 - 1 by omega)
        (originalFirstPerturbLiteralJetMixedAttach31 M h hP j J n x) c :=
  (M.literalPolyJetPMul_assoc31 S h i j false false J
    (show 0 + n = n + 1 - 1 by omega)
    (show (n + 1 - 1) + m = n + m + 1 - 1 by omega)
    (originalFirstPerturbLiteralJetAttachCoeff31 M h hP J) x c).symm

#print axioms originalFirstPerturbLiteralJetMixedAttach31
#print axioms originalFirstPerturbLiteralJetMixedAttach_reduce31
#print axioms originalFirstPerturbLiteralJetMixedAttach_right31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
