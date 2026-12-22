import HigherReconstruction.DiagonalTensorCompare
import HigherReconstruction.DiagonalMinimalSplit

/-!
# Comparison for every Eisenbud splitting

The only external hypothesis here is ordinary field Künneth
in its spanning form, not a completed Künneth assertion.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalTensor Side
open DiagonalPoint DiagonalResidue
theorem alpha_quasi (h : Nonlinear (embedPotential F))
    (κ : FieldKunneth.{u,max u v} k) : Quasi (alpha hb) :=
  alpha_quasi_of_minimal hb (minimal_split hb h) (constant_zero hb) κ

#print axioms alpha_quasi
end
end HigherReconstruction.DiagonalOrdinary
