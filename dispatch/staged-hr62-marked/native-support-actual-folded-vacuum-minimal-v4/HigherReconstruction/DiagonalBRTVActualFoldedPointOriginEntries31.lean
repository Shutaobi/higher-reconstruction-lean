import HigherReconstruction.DiagonalBRTVLiteralPointOriginEval31
import HigherReconstruction.DiagonalBRTVObjects
import HigherReconstruction.DiagonalTargetPoint
import HigherReconstruction.DiagonalMinimalSplit
import HigherReconstruction.DiagonalNonlinearPotential

/-! The literal folded point really has zero constant differential:
the displayed entries are the original D(b) in the existing basis
and the original Z2.evalOne. Reduce this actual matrix at the base
point with the established split minimality for F in the square
of the maximal ideal. No nonvanishing or minimality is postulated. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open DiagonalExterior ExteriorFiniteBasis DiagonalResidue
open PointRecovery PointRecovery.Morita LaurentEvaluateOne
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I} {b : I → P k I}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualFoldedPoint_entry_evalOne31 (hb : Splits F b) (i j : ExteriorFiniteBasis.Idx (Fintype.card I)) :
    (Z2.fold (point hb)).D i j = evalOne (P k I) (coeffs (D b) i j) := rfl

private theorem actualPointOrigin_entry_zero31
    (hmin : ∀ i, constantCoeff (b i) = 0) (i j : ExteriorFiniteBasis.Idx (Fintype.card I)) :
    origin k I (coeffs (D b) i j) = 0 := by
  rw [← small_entry,small_D hmin]
  simp [coeffs]

theorem actualFoldedPoint_entry_originZero31
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b) (i j : ExteriorFiniteBasis.Idx (Fintype.card I)) :
    constantCoeff ((Z2.fold (point hb)).D i j) = 0 := by
  rw [actualFoldedPoint_entry_evalOne31 hb,literalPointOrigin_evalOne_comm31]
  have hm : ∀ i, constantCoeff (b i) = 0 := minimal_split hb (nonlinear_origin h)
  rw [actualPointOrigin_entry_zero31 hm,map_zero]

#print axioms actualFoldedPoint_entry_evalOne31
#print axioms actualFoldedPoint_entry_originZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
