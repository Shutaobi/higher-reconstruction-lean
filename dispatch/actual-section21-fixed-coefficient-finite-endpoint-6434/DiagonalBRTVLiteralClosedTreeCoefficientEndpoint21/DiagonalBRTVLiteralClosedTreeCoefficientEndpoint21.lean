import HigherReconstruction.DiagonalBRTVLiteralClosedTreeCoefficientCover21
import HigherReconstruction.DiagonalBRTVLiteralTreeFactorFixedCoefficient21

/-! Select only the original endpoint's stored matrix over the already
chosen coefficient field. No induction constructing descended children
or identifying cone nodes is made here. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} {I : Type v} [Field k] {F : MvPowerSeries I k}
  {L : Subfield k} {K Z : Label F}
  {t : LiteralFiniteClosedMatrixTree21 (algebraMap k (MvPowerSeries I k)) K Z}

theorem literalClosedTreeCoefficientSupport_endpointMatrix21
    (h : LiteralClosedTreeCoefficientSupport21 L K t) :
    LiteralTreeMatrixHasCoefficients21 L Z.down.D := by
  cases h with
  | seed hd => exact hd
  | retract _ _ _ hd _ _ _ => exact hd
  | standardCone _ _ _ _ _ _ hd => exact hd

theorem literalClosedTreeCoefficientSupport_endpointFactor21
    (h : LiteralClosedTreeCoefficientSupport21 L K t)
    (f : LiteralTreeLiftedPotential21 F L) :
    Nonempty (LiteralTreeCoefficientFactor21 Z.down L f) := by
  obtain ⟨d,hd⟩ := literalClosedTreeCoefficientSupport_endpointMatrix21 h
  exact ⟨LiteralTreeCoefficientFactor21.of_matrixRead21 (f:=f) d hd⟩

#print axioms literalClosedTreeCoefficientSupport_endpointMatrix21
#print axioms literalClosedTreeCoefficientSupport_endpointFactor21
end HigherReconstruction.PointRecovery.Morita.Z2
end
