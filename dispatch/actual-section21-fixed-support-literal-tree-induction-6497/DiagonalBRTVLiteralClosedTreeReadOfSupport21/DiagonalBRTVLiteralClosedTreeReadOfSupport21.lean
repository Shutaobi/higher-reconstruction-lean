import HigherReconstruction.DiagonalBRTVLiteralClosedTreeRetractOfSupport21
import HigherReconstruction.DiagonalBRTVLiteralClosedTreeConeOfSupport21

/-! Dependent induction on the coefficient support of the specified old
tree. The same L, potential lift and generator factor are kept in every
branch. The input is one supported tree, not a uniform family. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} {I : Type v} [Field k]
  {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
  {K Z : Label F} (dK : LiteralTreeCoefficientFactor21 K.down L f)

local notation "ψ" => algebraMap k (MvPowerSeries I k)
local notation "φ" => algebraMap L (MvPowerSeries I L)
local notation "liftLabel" => literalTreeChosenFactorLabel21

theorem literalClosedTreeCoefficientRead_of_support21
    {t : LiteralFiniteClosedMatrixTree21 ψ K Z}
    (h : LiteralClosedTreeCoefficientSupport21 L K t) :
    ∃ dZ : LiteralTreeCoefficientFactor21 Z.down L f,
      ∃ t₀ : LiteralFiniteClosedMatrixTree21 φ (liftLabel dK) (liftLabel dZ),
        LiteralClosedTreeCoefficientRead21 dK dZ t t₀ := by
  induction h with
  | seed _ => exact ⟨dK,FiniteWitnessTree21.seed,.seed⟩
  | retract q _ _ hd hi hp hh ih =>
      obtain ⟨dY,t₀,child⟩ := ih
      obtain ⟨dX,r₀,read⟩ :=
        literalClosedTreeCoefficientRead_retract_of_support21 dK q child hd hi hp hh
      exact ⟨dX,FiniteWitnessTree21.retract ⟨q.1,r₀⟩ t₀,read⟩
  | standardCone c _ _ _ _ hc _ ihl ihr =>
      obtain ⟨_,_,readLeft⟩ := ihl
      obtain ⟨_,_,readRight⟩ := ihr
      exact literalClosedTreeCoefficientRead_cone_of_support21 dK c readLeft readRight hc

#print axioms literalClosedTreeCoefficientRead_of_support21
end HigherReconstruction.PointRecovery.Morita.Z2
end
