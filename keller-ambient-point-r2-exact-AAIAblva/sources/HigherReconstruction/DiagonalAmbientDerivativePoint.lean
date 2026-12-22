import HigherReconstruction.DiagonalAmbientHomDerivative
import HigherReconstruction.HHBarCharHyperComparison
import HigherReconstruction.DiagonalVectorLaw

/-! # The ambient mixed derivative on the actual chosen K
The ordinary algebra is identified using the existing literal
ordinaryIso, and both coefficient reads use the same exterior basis.
Neither statement uses Keller or a Hochschild-class model.
-/
noncomputable section

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open FormalDiagonalHessian FormalDiagonalSubstitution FormalSeriesPartial
  DiagonalOrdinary DiagonalPowerBoxes DiagonalRight DiagonalWeights
  DiagonalExterior ExteriorFiniteBasis LaurentEvaluateOne PointRecovery
open Characteristic.Upper PointRecovery.Morita

universe u v
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I]
  {F : P k I} {b : I → P k I} {m : ℤ}

set_option maxHeartbeats 740000
set_option maxRecDepth 5000

/-- On a homogeneous Laurent coefficient the read at u=1 commutes
with the coefficient derivative, since the Laurent power is fixed. -/
omit [Fintype I] in
theorem evalOne_derivative_mono (j : I) {a : Periodic (R k I)} (ha : Mono m a) :
    evalOne (R k I) (FormalDiagonalHessian.deriv j a) =
      coordDeriv (R:=k) j (evalOne (R k I) a) := by
  rw [ha.pack]
  simp only [FormalDiagonalHessian.deriv,periodicDeriv_single,evalOne_single]

/-- The original ordinaryIso, with the two equal underlying
homogeneous arrow types written with their actual probes. -/
abbrev pointArrow (hb : _root_.HigherReconstruction.DiagonalMixed.Splits F b) (n : ℤ) (x : (ordinaryK b).X n) :
    Ar (point hb) (point hb) n :=
  (Hyper.Differential.ordinaryIso hb).eq n x

theorem pointArrow_matrix (hb : _root_.HigherReconstruction.DiagonalMixed.Splits F b) (n : ℤ) (x : (ordinaryK b).X n)
    (r s : Leg I) :
    Z2.matrix (pointArrow hb n x) r s = evalOne (R k I) (coeffs x.val r s) := rfl

/-- Restrict the mixed coefficient derivative to K. It is the
existing actual ordinary-matrix derivative, before cohomology. -/
theorem point_derivative_agrees (hb : _root_.HigherReconstruction.DiagonalMixed.Splits F b) (j : I) (n : ℤ)
    (x : (ordinaryK b).X n) :
    Z2.differentiate (coordDeriv (R:=k) j) (pointArrow hb n x) =
      pointArrow hb n ⟨Vector.field j x.val, Vector.weight j x.val x.property⟩ := by
  apply Z2.injective
  ext r s : 1
  have h := Z2.mono (pointArrow hb n x) r s
  change Mono _ (coeffs x.val r s) at h
  rw [Z2.differentiate_matrix,Matrix.of_apply,pointArrow_matrix,pointArrow_matrix]
  change coordDeriv (R:=k) j (evalOne (R k I) (coeffs x.val r s)) =
    evalOne (R k I) (coeffs (Vector.field j x.val) r s)
  rw [Vector.field_coeff]
  exact (evalOne_derivative_mono j h).symm

/-- In particular the ambient degree-one correction reads exactly
the same derivative of D b used by the existing one-object cocycle. -/
theorem point_correction_agrees (hb : _root_.HigherReconstruction.DiagonalMixed.Splits F b) (j : I) :
    Z2.differentiate (coordDeriv (R:=k) j) (Z2.odd (point hb)) =
      pointArrow hb 1 ⟨Vector.field j (DiagonalOrdinary.D b), Vector.weight j (DiagonalOrdinary.D b) (D_degree b)⟩ :=
  point_derivative_agrees hb j 1 ⟨DiagonalOrdinary.D b, D_degree b⟩

#print axioms evalOne_derivative_mono
#print axioms pointArrow_matrix
#print axioms point_derivative_agrees
#print axioms point_correction_agrees
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
