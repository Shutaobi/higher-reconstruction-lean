import HigherReconstruction.DiagonalBRTVLiteralClosedTreeCoefficientCover21
import HigherReconstruction.DiagonalBRTVLiteralTreeFactorFixedCoefficient21

/-! A supported old tree already contains the differential of its seed over
the very same L. No further coefficient-field selection is needed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} {I : Type v} [Field k] {F : MvPowerSeries I k}
  {L : Subfield k} {K Z : Label F}
  {t : LiteralFiniteClosedMatrixTree21 (algebraMap k (MvPowerSeries I k)) K Z}

theorem literalClosedTreeCoefficientSupport_rootMatrix21
    (h : LiteralClosedTreeCoefficientSupport21 L K t) :
    LiteralTreeMatrixHasCoefficients21 L K.down.D := by
  induction h with
  | seed hd => exact hd
  | retract _ _ _ _ _ _ _ ih => exact ih
  | standardCone _ _ _ _ _ _ _ ih _ => exact ih

theorem literalClosedTreeCoefficientSupport_rootFactor21
    (h : LiteralClosedTreeCoefficientSupport21 L K t)
    (f : LiteralTreeLiftedPotential21 F L) :
    Nonempty (LiteralTreeCoefficientFactor21 K.down L f) := by
  obtain ⟨d,hd⟩ := literalClosedTreeCoefficientSupport_rootMatrix21 h
  exact ⟨LiteralTreeCoefficientFactor21.of_matrixRead21 (f:=f) d hd⟩

#print axioms literalClosedTreeCoefficientSupport_rootMatrix21
#print axioms literalClosedTreeCoefficientSupport_rootFactor21
end HigherReconstruction.PointRecovery.Morita.Z2
end
