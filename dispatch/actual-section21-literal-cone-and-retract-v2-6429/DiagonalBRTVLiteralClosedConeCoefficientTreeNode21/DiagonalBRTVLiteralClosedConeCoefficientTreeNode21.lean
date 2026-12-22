import HigherReconstruction.DiagonalBRTVLiteralClosedConeCoefficientArrow21
import HigherReconstruction.DiagonalBRTVLiteralStandardConeCoefficientBlock21
import HigherReconstruction.DiagonalBRTVLiteralFiniteClosedMatrixTree21

/-! A single cone constructor with given small children. Read the very
same old closed first arrow and its literal block, not a chosen
isomorphic cone. Nothing is asserted about constructing the children. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {I : Type v}
  {F : MvPowerSeries I k} {L : Subfield k}
  {f : LiteralTreeLiftedPotential21 F L} {K Q T : Label F}
  (dK : LiteralTreeCoefficientFactor21 K.down L f)
  (dQ : LiteralTreeCoefficientFactor21 Q.down L f)
  (dT : LiteralTreeCoefficientFactor21 T.down L f)

local notation "ψ" => algebraMap k (MvPowerSeries I k)
local notation "ψ₀" => algebraMap L (MvPowerSeries I L)
local notation "K₀" => literalTreeChosenFactorLabel21 dK
local notation "Q₀" => literalTreeChosenFactorLabel21 dQ
local notation "T₀" => literalTreeChosenFactorLabel21 dT

theorem literalClosedConeCoefficientTreeNode21
    (c : ((literal ψ F).dg).ZMap Q T 0)
    (x : Matrix T.down.size.idx Q.down.size.idx (MvPowerSeries I L))
    (hx : x.map (MvPowerSeries.map L.subtype) = literalClosedMatrix21 ψ c)
    (left : LiteralFiniteClosedMatrixTree21 ψ₀ K₀ Q₀)
    (right : LiteralFiniteClosedMatrixTree21 ψ₀ K₀ T₀) :
    ∃ c₀ : ((literal ψ₀ f.val).dg).ZMap Q₀ T₀ 0,
      ∃ dC : LiteralTreeCoefficientFactor21 (literalStandardConeOfClosed21 ψ c).down L f,
        ∃ node : LiteralFiniteClosedMatrixTree21 ψ₀ K₀ (literalTreeChosenFactorLabel21 dC),
          (literalClosedMatrix21 ψ₀ c₀).map (MvPowerSeries.map L.subtype) =
            literalClosedMatrix21 ψ c ∧
          literalTreeChosenFactorLabel21 dC = literalStandardConeOfClosed21 ψ₀ c₀ ∧
          HEq node (show LiteralFiniteClosedMatrixTree21 ψ₀ K₀
              (literalStandardConeOfClosed21 ψ₀ c₀) from
            FiniteWitnessTree21.standardCone c₀ left right) := by
  obtain ⟨c₀,hc⟩ := literalClosedConeCoefficientArrow21 dQ dT c x hx
  let dC := literalStandardConeCoefficientFactor21 dQ dT c c₀ hc
  let node : LiteralFiniteClosedMatrixTree21 ψ₀ K₀ (literalStandardConeOfClosed21 ψ₀ c₀) :=
    FiniteWitnessTree21.standardCone c₀ left right
  exact ⟨c₀,dC,node,hc,literalStandardConeCoefficientFactor_label21 dQ dT c c₀ hc,HEq.rfl⟩

#print axioms literalClosedConeCoefficientTreeNode21
end HigherReconstruction.PointRecovery.Morita.Z2
end
