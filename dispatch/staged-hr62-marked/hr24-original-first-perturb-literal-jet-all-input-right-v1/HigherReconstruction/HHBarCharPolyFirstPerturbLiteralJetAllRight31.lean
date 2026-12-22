import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetAfterD31
import HigherReconstruction.HHBarCharPolyFirstPerturbAfterRightJet31

/-! On the actual literal jet pair, the original after differential obeys
the right Leibniz law on arbitrary jet inputs. No dg cell is bundled. -/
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

/-- Right multiplication on the two actual graded jet terms. The lower
coordinate is reindexed by one, but acquires no multiplication sign. -/
def originalFirstPerturbLiteralJetRightValue31 (M : Omission T b) (h : S ⊆ T)
    (J : ℕ) (n m p : ℤ) (e : n + m = p)
    (z : M.literalPolyJetHomTerm31 S h false false J n ×
      M.literalPolyJetHomTerm31 S h false false J (n - 1))
    (c : M.literalPolyJetHomTerm31 S h false false J m) :
    M.literalPolyJetHomTerm31 S h false false J p ×
      M.literalPolyJetHomTerm31 S h false false J (p - 1) :=
  (M.literalPolyJetPMul31 S h false false false J e z.1 c,
    M.literalPolyJetPMul31 S h false false false J (show (n - 1) + m = p - 1 by omega) z.2 c)

theorem originalFirstPerturbLiteralJetRightValue_reduce31 (M : Omission T b) (h : S ⊆ T)
    (J : ℕ) (n m p : ℤ) (e : n + m = p)
    (x : polySpace k S n) (y : polySpace k S (n - 1)) (c : polySpace k S m) :
    originalFirstPerturbLiteralJetRightValue31 M h J n m p e
      (M.literalPolyJetReduce31 S h false false J n x,
        M.literalPolyJetReduce31 S h false false J (n - 1) y)
      (M.literalPolyJetReduce31 S h false false J m c) =
    (M.literalPolyJetReduce31 S h false false J p (pmul S e x c),
      M.literalPolyJetReduce31 S h false false J (p - 1)
        (pmul S (show (n - 1) + m = p - 1 by omega) y c)) :=
  Prod.ext
    (M.literalPolyJetPMul_mk31 S h false false false J e x c)
    (M.literalPolyJetPMul_mk31 S h false false false J
      (show (n - 1) + m = p - 1 by omega) y c)

/-- The same signed law now holds for arbitrary elements of the literal
two-coordinate quotient and arbitrary homogeneous jet right coefficients. -/
theorem originalFirstPerturbLiteralJetAfterD_right_leibniz31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) (n m : ℤ)
    (z : M.literalPolyJetHomTerm31 S h false false J n ×
      M.literalPolyJetHomTerm31 S h false false J (n - 1))
    (c : M.literalPolyJetHomTerm31 S h false false J m) :
    originalFirstPerturbLiteralJetAfterD31 M h hP J (n + m)
      (originalFirstPerturbLiteralJetRightValue31 M h J n m (n + m) rfl z c) =
    originalFirstPerturbLiteralJetRightValue31 M h J (n + 1) m (n + m + 1) (by omega)
      (originalFirstPerturbLiteralJetAfterD31 M h hP J n z) c +
    sign n (originalFirstPerturbLiteralJetRightValue31 M h J n (m + 1) (n + m + 1) (by omega)
      z ((M.literalPolyJetArrows31 S h false false J).d m c)) := by
  let C := M.morphisms false false S h
  let a : _root_.Polynomial k := _root_.Polynomial.X ^ J
  obtain ⟨x, hx⟩ := (principalScalarSub31 C a n).mkQ_surjective z.1
  obtain ⟨y, hy⟩ := (principalScalarSub31 C a (n - 1)).mkQ_surjective z.2
  obtain ⟨c₀, hc₀⟩ := (principalScalarSub31 C a m).mkQ_surjective c
  have hz : (M.literalPolyJetReduce31 S h false false J n x,
      M.literalPolyJetReduce31 S h false false J (n - 1) y) = z :=
    Prod.ext hx hy
  have hc : M.literalPolyJetReduce31 S h false false J m c₀ = c := hc₀
  rw [← hz, ← hc]
  rw [originalFirstPerturbLiteralJetRightValue_reduce31 M h J n m (n + m) rfl x y c₀,
    originalFirstPerturbLiteralJetAfterD_reduce31 M h hP J (n + m) (pmul S rfl x c₀)
      (pmul S (show (n - 1) + m = n + m - 1 by omega) y c₀),
    originalFirstPerturbLiteralJetAfterD_reduce31 M h hP J n x y]
  exact originalFirstPerturbPolynomialCone_after_right_jet_leibniz31 M h hP J n m x y c₀

#print axioms originalFirstPerturbLiteralJetRightValue_reduce31
#print axioms originalFirstPerturbLiteralJetAfterD_right_leibniz31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
