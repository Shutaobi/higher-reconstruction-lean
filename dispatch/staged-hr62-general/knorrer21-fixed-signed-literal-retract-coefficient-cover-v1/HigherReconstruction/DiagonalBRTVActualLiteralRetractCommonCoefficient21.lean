import HigherReconstruction.DiagonalBRTVLiteralSignedRetractRowsCountable21
import HigherReconstruction.DiagonalBRTVLiteralSignedRetractRowsRead21

/-! The common coefficient field for this exact original literal retract.
This proves only scalar lifting of its original finite rows and equations,
not descent of a quasi-isomorphism or of any ambient model. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open ContactDescent.Small
universe u v
variable {k : Type u} {I : Type v} [Field k] [Finite I] {F : MvPowerSeries I k}
private abbrev literalRetractCoeffTable21 (k : Type u) [Field k] (F : MvPowerSeries I k) :=
  (literal (algebraMap k (MvPowerSeries I k)) F).dg
local notation "L₀" => literalRetractCoeffTable21 k F
variable {Q T : Label F} {n : ℤ}

theorem actualLiteralRetract_commonCoeffCover21
    (t : (L₀).FiniteClosedGradedRetract21 Q T n) :
    Cover (fun L : Subfield k => ∃ (f : MvPowerSeries I L)
      (r : LiteralSignedRetractRows21 (MvPowerSeries I L) Q.down.size T.down.size),
      MvPowerSeries.map L.subtype f = F ∧
      r.changeCoeffs21 (MvPowerSeries.map L.subtype) =
        literalClosedGradedRetractRows21 (algebraMap k (MvPowerSeries I k)) t ∧
      r.Valid f n) :=
  LiteralSignedRetractRows21.cover_valid21
    (literalClosedGradedRetractRows_valid21 (algebraMap k (MvPowerSeries I k)) t)

theorem actualLiteralRetract_countableCoeff21
    (t : (L₀).FiniteClosedGradedRetract21 Q T n) :
    ∃ L : Subfield k, Countable L ∧ ∃ (f : MvPowerSeries I L)
      (r : LiteralSignedRetractRows21 (MvPowerSeries I L) Q.down.size T.down.size),
      MvPowerSeries.map L.subtype f = F ∧
      r.changeCoeffs21 (MvPowerSeries.map L.subtype) =
        literalClosedGradedRetractRows21 (algebraMap k (MvPowerSeries I k)) t ∧
      r.Valid f n :=
  (actualLiteralRetract_commonCoeffCover21 t).get

#print axioms actualLiteralRetract_commonCoeffCover21
#print axioms actualLiteralRetract_countableCoeff21
end HigherReconstruction.PointRecovery.Morita.Z2
end
