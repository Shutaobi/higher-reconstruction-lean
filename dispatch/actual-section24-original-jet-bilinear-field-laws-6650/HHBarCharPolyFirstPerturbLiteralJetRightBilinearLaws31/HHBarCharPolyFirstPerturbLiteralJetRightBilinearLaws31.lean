import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetRightBilinear31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetRightUnit31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetRightAssoc31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetAllRight31

/-! Put the three already established false,false laws in the coefficient-first
field shape of DiagonalRight.ModuleR, on the same literal after jet pair.
No module or new source/category is bundled. -/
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

theorem originalFirstPerturbLiteralJetRightBilinear_toValue31
    (M : Omission T b) (h : S ⊆ T) (J : ℕ) (n m p : ℤ) (e : n + m = p)
    (z : M.literalPolyJetHomTerm31 S h false false J n ×
      M.literalPolyJetHomTerm31 S h false false J (n - 1))
    (c : M.literalPolyJetHomTerm31 S h false false J m) :
    originalFirstPerturbLiteralJetRightBilinear31 M h J n m p e c z =
      originalFirstPerturbLiteralJetRightValue31 M h J n m p e z c :=
  originalFirstPerturbLiteralJetRightBilinear_eval31 M h J n m p e c z

theorem originalFirstPerturbLiteralJetRightBilinear_unit31
    (M : Omission T b) (h : S ⊆ T) (J : ℕ) (n : ℤ)
    (z : M.literalPolyJetHomTerm31 S h false false J n ×
      M.literalPolyJetHomTerm31 S h false false J (n - 1)) :
    originalFirstPerturbLiteralJetRightBilinear31 M h J n 0 n (add_zero n)
        (M.literalPolyJetUnit31 S h false J) z = z :=
  (originalFirstPerturbLiteralJetRightBilinear_eval31 M h J n 0 n (add_zero n)
    (M.literalPolyJetUnit31 S h false J) z).trans
    (originalFirstPerturbLiteralJetRightPair_unit31 M h J n z)

theorem originalFirstPerturbLiteralJetRightBilinear_assoc31
    (M : Omission T b) (h : S ⊆ T) (J : ℕ) (n m l : ℤ)
    (z : M.literalPolyJetHomTerm31 S h false false J n ×
      M.literalPolyJetHomTerm31 S h false false J (n - 1))
    (c : M.literalPolyJetHomTerm31 S h false false J m)
    (a : M.literalPolyJetHomTerm31 S h false false J l) :
    originalFirstPerturbLiteralJetRightBilinear31 M h J (n + m) l (n + m + l) rfl a
        (originalFirstPerturbLiteralJetRightBilinear31 M h J n m (n + m) rfl c z) =
      originalFirstPerturbLiteralJetRightBilinear31 M h J n (m + l) (n + m + l)
        (by omega) (M.literalPolyJetPMul31 S h false false false J rfl c a) z := by
  simp only [originalFirstPerturbLiteralJetRightBilinear_eval31]
  exact originalFirstPerturbLiteralJetRightPair_assoc31 M h J n m l z c a

theorem originalFirstPerturbLiteralJetRightBilinear_leibniz31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) (n m : ℤ)
    (z : M.literalPolyJetHomTerm31 S h false false J n ×
      M.literalPolyJetHomTerm31 S h false false J (n - 1))
    (c : M.literalPolyJetHomTerm31 S h false false J m) :
    originalFirstPerturbLiteralJetAfterD31 M h hP J (n + m)
        (originalFirstPerturbLiteralJetRightBilinear31 M h J n m (n + m) rfl c z) =
    originalFirstPerturbLiteralJetRightBilinear31 M h J (n + 1) m (n + m + 1) (by omega)
        c (originalFirstPerturbLiteralJetAfterD31 M h hP J n z) +
      DiagonalWeights.twist n
        (originalFirstPerturbLiteralJetRightBilinear31 M h J n (m + 1) (n + m + 1) (by omega)
          ((M.literalPolyJetArrows31 S h false false J).d m c) z) := by
  simp only [originalFirstPerturbLiteralJetRightBilinear_toValue31]
  exact originalFirstPerturbLiteralJetAfterD_right_leibniz31 M h hP J n m z c

#print axioms originalFirstPerturbLiteralJetRightBilinear_toValue31
#print axioms originalFirstPerturbLiteralJetRightBilinear_unit31
#print axioms originalFirstPerturbLiteralJetRightBilinear_assoc31
#print axioms originalFirstPerturbLiteralJetRightBilinear_leibniz31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
