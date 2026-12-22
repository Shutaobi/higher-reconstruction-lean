import HigherReconstruction.HHBarCharPrismPrincipalJetComplex31
import HigherReconstruction.HHBarCharPolyProduct
import HigherReconstruction.HHBarCharPrismLiteralRelativeJetRing

/-! Same two objects, literal differential, and the original degree-zero
unit in the principal J_N quotient. No new category laws or class input. -/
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

abbrev literalPolyJetArrows31 (M : Omission T b) (S : Finset I) (h : S ⊆ T)
    (i j : Bool) (N : ℕ) : Cochain (RelativeJetRing k N) :=
  principalScalarJetCochain31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N)

abbrev literalPolyJetReduce31 (M : Omission T b) (S : Finset I) (h : S ⊆ T)
    (i j : Bool) (N : ℕ) (p : ℤ) :
    (M.morphisms i j S h).X p →ₛₗ[Ideal.Quotient.mk (relativeJetIdeal k N)]
      (M.literalPolyJetArrows31 S h i j N).X p :=
  principalScalarReduction31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) p

theorem literalPolyJetD_reduce31 (M : Omission T b) (S : Finset I) (h : S ⊆ T)
    (i j : Bool) (N : ℕ) (p : ℤ) (x : (M.morphisms i j S h).X p) :
    (M.literalPolyJetArrows31 S h i j N).d p (M.literalPolyJetReduce31 S h i j N p x) =
      M.literalPolyJetReduce31 S h i j N (p + 1) ((M.morphisms i j S h).d p x) :=
  rfl

def literalPolyJetUnit31 (M : Omission T b) (S : Finset I) (h : S ⊆ T)
    (i : Bool) (N : ℕ) : (M.literalPolyJetArrows31 S h i i N).X 0 :=
  M.literalPolyJetReduce31 S h i i N 0 (punit k S)

#print axioms literalPolyJetArrows31
#print axioms literalPolyJetReduce31
#print axioms literalPolyJetD_reduce31
#print axioms literalPolyJetUnit31
end HigherReconstruction.Characteristic.K.Axis.Omission
