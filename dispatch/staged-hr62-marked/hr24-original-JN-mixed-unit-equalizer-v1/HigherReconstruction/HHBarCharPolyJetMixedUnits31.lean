import HigherReconstruction.HHBarCharPolyJetDifferentialUnit31
import HigherReconstruction.HHBarCharPolyJetProduct31

/-! Both actual endpoint units act on the same oriented mixed Hom block
over the literal J_N. No total all-functions quotient is involved. -/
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

theorem literalPolyJetPMul_unit31 (M : Omission T b) (S : Finset I) (h : S ⊆ T)
    (i j : Bool) (N : ℕ) (p : ℤ) (z : M.literalPolyJetHomTerm31 S h i j N p) :
    M.literalPolyJetPMul31 S h i j j N (zero_add p) (M.literalPolyJetUnit31 S h j N) z = z ∧
    M.literalPolyJetPMul31 S h i i j N (add_zero p) z (M.literalPolyJetUnit31 S h i N) = z := by
  obtain ⟨x, rfl⟩ :=
    (principalScalarSub31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) p).mkQ_surjective z
  constructor
  · change M.literalPolyJetPMul31 S h i j j N (zero_add p)
        (principalScalarReduction31 (M.morphisms j j S h) (_root_.Polynomial.X ^ N) 0 (punit k S))
        (principalScalarReduction31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) p x) =
      principalScalarReduction31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) p x
    rw [M.literalPolyJetPMul_mk31 S h i j j N (zero_add p) (punit k S) x, (pmul_unit S x).1]
  · change M.literalPolyJetPMul31 S h i i j N (add_zero p)
        (principalScalarReduction31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) p x)
        (principalScalarReduction31 (M.morphisms i i S h) (_root_.Polynomial.X ^ N) 0 (punit k S)) =
      principalScalarReduction31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) p x
    rw [M.literalPolyJetPMul_mk31 S h i i j N (add_zero p) x (punit k S), (pmul_unit S x).2]

#print axioms literalPolyJetPMul_unit31
end HigherReconstruction.Characteristic.K.Axis.Omission
