import HigherReconstruction.DiagonalBRTVLiteralDegreeMinusOneBoundaryCertificate21
import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientSignedWitness21

/-! Attach the separately checked raw signed equation to the one
actual native defect at its already chosen coefficient factor. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} {I : Type v} [Field k]
variable {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
variable {Q T : Label F} {n : ℤ}
variable {dQ : LiteralTreeCoefficientFactor21 Q.down L f}
variable {dT : LiteralTreeCoefficientFactor21 T.down L f}
variable {r : (literalCoeffRetractTable21 k F).FiniteClosedGradedRetract21 Q T n}

def literalClosedRetractCoefficientBoundaryCertificate21
    (arrows : LiteralClosedRetractCoefficientArrows21 dQ dT r) :
    LiteralDegreeMinusOneBoundaryCertificate21 L.subtype
      (literalTreeChosenFactorLabel21 dQ) (literalClosedRetractCoefficientDefect21 arrows) := by
  let q0 := literalTreeChosenFactorLabel21 dQ
  let w : q0.down.size.entries q0.down.size (MvPowerSeries I k) (-1) :=
    literalClosedRetractCoefficientBigHomotopy21 r
  refine ⟨w,?_⟩
  exact literalClosedRetractCoefficientSignedWitness21 arrows

#print axioms literalClosedRetractCoefficientBoundaryCertificate21
end HigherReconstruction.PointRecovery.Morita.Z2
end
