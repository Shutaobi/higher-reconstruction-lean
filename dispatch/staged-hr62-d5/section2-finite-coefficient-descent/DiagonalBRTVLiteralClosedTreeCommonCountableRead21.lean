import HigherReconstruction.DiagonalBRTVLiteralClosedTreeRootCoefficient21
import HigherReconstruction.DiagonalBRTVLiteralClosedTreeReadOfSupport21

/-! A single countable field suffices for one already specified old closed
tree. The root, potential and all literal nodes use that very field. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} {I : Type v} [Field k] [Finite I]
  {F : MvPowerSeries I k} {K Z : Label F}

theorem literalClosedTree_commonCountableRead21
    (t : LiteralFiniteClosedMatrixTree21 (algebraMap k (MvPowerSeries I k)) K Z)
    (Lpre : Subfield k) [Countable Lpre] :
    ∃ L : Subfield k, Countable L ∧ Lpre ≤ L ∧
      ∃ (f : LiteralTreeLiftedPotential21 F L)
        (dK : LiteralTreeCoefficientFactor21 K.down L f)
        (dZ : LiteralTreeCoefficientFactor21 Z.down L f),
        ∃ t₀ : LiteralFiniteClosedMatrixTree21 (algebraMap L (MvPowerSeries I L))
            (literalTreeChosenFactorLabel21 dK) (literalTreeChosenFactorLabel21 dZ),
          LiteralClosedTreeCoefficientRead21 dK dZ t t₀ := by
  obtain ⟨L,hL,hle,⟨a,ha⟩,ht⟩ := literalClosedTree_commonCountableCoefficients21 t Lpre
  let f : LiteralTreeLiftedPotential21 F L := ⟨a,ha⟩
  obtain ⟨dK⟩ := literalClosedTreeCoefficientSupport_rootFactor21 ht f
  obtain ⟨dZ,t₀,hr⟩ := literalClosedTreeCoefficientRead_of_support21 dK ht
  exact ⟨L,hL,hle,f,dK,dZ,t₀,hr⟩

#print axioms literalClosedTree_commonCountableRead21
end HigherReconstruction.PointRecovery.Morita.Z2
end
