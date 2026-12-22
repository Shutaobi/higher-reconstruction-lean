import HigherReconstruction.DiagonalBRTVLiteralClosedTreeCoefficientRead21
import HigherReconstruction.DiagonalBRTVLiteralClosedTreeCoefficientCover21
import HigherReconstruction.DiagonalBRTVLiteralClosedConeCoefficientTreeNode21

/-! Attach just the original closed cone to two already related children.
Its endpoint is read from the actual signed block, not a replacement cone. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} {I : Type v} [Field k]
  {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
  {K Q T : Label F} (dK : LiteralTreeCoefficientFactor21 K.down L f)

local notation "ψ" => algebraMap k (MvPowerSeries I k)
local notation "φ" => algebraMap L (MvPowerSeries I L)
local notation "liftLabel" => literalTreeChosenFactorLabel21

theorem literalClosedTreeCoefficientRead_cone_of_support21
    (c : ((literal ψ F).dg).ZMap Q T 0)
    {left : LiteralFiniteClosedMatrixTree21 ψ K Q}
    {right : LiteralFiniteClosedMatrixTree21 ψ K T}
    {dQ : LiteralTreeCoefficientFactor21 Q.down L f}
    {dT : LiteralTreeCoefficientFactor21 T.down L f}
    {left₀ : LiteralFiniteClosedMatrixTree21 φ (liftLabel dK) (liftLabel dQ)}
    {right₀ : LiteralFiniteClosedMatrixTree21 φ (liftLabel dK) (liftLabel dT)}
    (readLeft : LiteralClosedTreeCoefficientRead21 dK dQ left left₀)
    (readRight : LiteralClosedTreeCoefficientRead21 dK dT right right₀)
    (hc : LiteralTreeMatrixHasCoefficients21 L (literalClosedMatrix21 ψ c)) :
    ∃ dC : LiteralTreeCoefficientFactor21 (literalStandardConeOfClosed21 ψ c).down L f,
      ∃ node : LiteralFiniteClosedMatrixTree21 φ (liftLabel dK) (liftLabel dC),
        LiteralClosedTreeCoefficientRead21 dK dC
          (FiniteWitnessTree21.standardCone c left right) node := by
  obtain ⟨x,hx⟩ := hc
  obtain ⟨c₀,dC,node,hRead,hLabel,hNode⟩ :=
    literalClosedConeCoefficientTreeNode21 dK dQ dT c x hx left₀ right₀
  refine ⟨dC,node,?_⟩
  exact LiteralClosedTreeCoefficientRead21.standardCone
    (dK:=dK) (dQ:=dQ) (dT:=dT) c c₀ hRead readLeft readRight dC hLabel node hNode

#print axioms literalClosedTreeCoefficientRead_cone_of_support21
end HigherReconstruction.PointRecovery.Morita.Z2
end
