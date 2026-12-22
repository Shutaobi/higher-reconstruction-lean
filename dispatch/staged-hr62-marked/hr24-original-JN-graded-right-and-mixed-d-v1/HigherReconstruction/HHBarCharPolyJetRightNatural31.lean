import HigherReconstruction.HHBarCharPolyJetAssoc31
import HigherReconstruction.HHBarCharPolyJetMixedUnitEqualizer31

/-! Native full graded right-action naturality on every actual incoming
object and every homogeneous arrow, by the descended associativity. -/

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

variable (M : Omission T b) (S : Finset I) (h : S ⊆ T) (i j : Bool) (N : ℕ) (s : ℤ)

def literalPolyJetRightNatural31 (F : M.literalPolyJetYonedaFamily31 S h i j N s) : Prop :=
  ∀ (a c : Bool) (p q : ℤ) (x : M.literalPolyJetHomTerm31 S h c i N p)
    (y : M.literalPolyJetHomTerm31 S h a c N q),
    F a (p + q) (M.literalPolyJetPMul31 S h a c i N rfl x y) =
      M.literalPolyJetPMul31 S h a c j N (show s + p + q = s + (p + q) by omega) (F c p x) y

theorem literalPolyJetLeftMul_rightNatural31
    (z : M.literalPolyJetHomTerm31 S h i j N (s + 0)) :
    M.literalPolyJetRightNatural31 S h i j N s (M.literalPolyJetLeftMulFamily31 S h i j N s z) := by
  intro a c p q x y
  exact (M.literalPolyJetPMul_assoc31 S h a c i j N
    (show (s + 0) + p = s + p by rw [add_zero])
    (show s + p + q = s + (p + q) by omega) z x y).symm

theorem literalPolyJetEqualized_rightNatural31 (F : M.literalPolyJetYonedaFamily31 S h i j N s)
    (hF : M.literalPolyJetUnitEqualized31 S h i j N s F) :
    M.literalPolyJetRightNatural31 S h i j N s F := by
  let z := F i 0 (M.literalPolyJetUnit31 S h i N)
  have hz : F = M.literalPolyJetLeftMulFamily31 S h i j N s z :=
    (M.literalPolyJetUnitEqualized_iff31 S h i j N s F).mp hF
  rw [hz]
  exact M.literalPolyJetLeftMul_rightNatural31 S h i j N s z

#print axioms literalPolyJetLeftMul_rightNatural31
#print axioms literalPolyJetEqualized_rightNatural31
end HigherReconstruction.Characteristic.K.Axis.Omission
