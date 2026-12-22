import HigherReconstruction.HHBarCharPrismPrincipalJetBilinear31
import HigherReconstruction.HHBarCharPolyProduct
import HigherReconstruction.HHBarCharPrismLiteralRelativeJetRing

/-! The same original polynomial two-object composition over the literal J_N. -/
noncomputable section

namespace HigherReconstruction.Characteristic.K.Axis.Omission

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

abbrev literalPolyJetHomTerm31 (M : Omission T b) (S : Finset I) (h : S ⊆ T)
    (i j : Bool) (N : ℕ) (p : ℤ) :=
  principalScalarTerm31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) p

def literalPolyJetPMul31 (M : Omission T b) (S : Finset I) (h : S ⊆ T)
    (i j l : Bool) (N : ℕ) {p q n : ℤ} (e : p + q = n) :
    M.literalPolyJetHomTerm31 S h j l N p →ₗ[RelativeJetRing k N]
      M.literalPolyJetHomTerm31 S h i j N q →ₗ[RelativeJetRing k N]
        M.literalPolyJetHomTerm31 S h i l N n :=
  principalScalarJetBilinear31 (M.morphisms j l S h) (M.morphisms i j S h)
    (M.morphisms i l S h) (_root_.Polynomial.X ^ N) p q n (pmul S e)

theorem literalPolyJetPMul_mk31 (M : Omission T b) (S : Finset I) (h : S ⊆ T)
    (i j l : Bool) (N : ℕ) {p q n : ℤ} (e : p + q = n)
    (x : (M.morphisms j l S h).X p) (y : (M.morphisms i j S h).X q) :
    M.literalPolyJetPMul31 S h i j l N e
        (principalScalarReduction31 (M.morphisms j l S h) (_root_.Polynomial.X ^ N) p x)
        (principalScalarReduction31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) q y) =
      principalScalarReduction31 (M.morphisms i l S h) (_root_.Polynomial.X ^ N) n
        (pmul S e x y) :=
  principalScalarJetBilinear_mk31 (M.morphisms j l S h) (M.morphisms i j S h)
    (M.morphisms i l S h) (_root_.Polynomial.X ^ N) p q n (pmul S e) x y

#print axioms literalPolyJetPMul31
#print axioms literalPolyJetPMul_mk31
end HigherReconstruction.Characteristic.K.Axis.Omission
