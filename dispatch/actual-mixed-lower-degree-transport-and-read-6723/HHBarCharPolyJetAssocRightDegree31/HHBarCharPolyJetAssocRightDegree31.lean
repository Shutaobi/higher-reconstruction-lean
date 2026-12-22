import HigherReconstruction.HHBarCharPolyJetAssoc31

/-! Associativity of the same original multiplication, with the degree
of its right inner product fixed by the caller. -/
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

theorem literalPolyJetPMul_assoc_rightDegree31 (M : Omission T b) (S : Finset I) (h : S ⊆ T)
    (a c i j : Bool) (N : ℕ) {p q r m n t : ℤ}
    (e : p + q = m) (e' : m + r = n) (er : q + r = t)
    (x : M.literalPolyJetHomTerm31 S h i j N p)
    (y : M.literalPolyJetHomTerm31 S h c i N q)
    (z : M.literalPolyJetHomTerm31 S h a c N r) :
    M.literalPolyJetPMul31 S h a c j N e' (M.literalPolyJetPMul31 S h c i j N e x y) z =
      M.literalPolyJetPMul31 S h a i j N (show p + t = n by omega) x
        (M.literalPolyJetPMul31 S h a c i N er y z) := by
  subst t
  exact M.literalPolyJetPMul_assoc31 S h a c i j N e e' x y z

#print axioms literalPolyJetPMul_assoc_rightDegree31
end HigherReconstruction.Characteristic.K.Axis.Omission
