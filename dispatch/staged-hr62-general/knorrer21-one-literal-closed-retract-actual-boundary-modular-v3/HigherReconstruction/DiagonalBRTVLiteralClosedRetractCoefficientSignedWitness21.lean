import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientDefectRawRead21

/-! Read the exact original homotopy on its original Shape carrier.
Only the one selected raw boundary equation is exposed to the facade. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} {I : Type v} [Field k]
variable {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
variable {Q T : Label F} {n : ℤ}
variable {dQ : LiteralTreeCoefficientFactor21 Q.down L f}
variable {dT : LiteralTreeCoefficientFactor21 T.down L f}
variable {r : (literalCoeffRetractTable21 k F).FiniteClosedGradedRetract21 Q T n}

def literalClosedRetractCoefficientBigHomotopy21
    (r : (literalCoeffRetractTable21 k F).FiniteClosedGradedRetract21 Q T n) :
    Q.down.size.entries Q.down.size (MvPowerSeries I k) (-1) :=
  literalMatrixToSlot31 (algebraMap k (MvPowerSeries I k)) Q Q (-1) r.homotopy

theorem literalClosedRetractCoefficientSignedWitness21
    (arrows : LiteralClosedRetractCoefficientArrows21 dQ dT r) :
    dQ.D.map (MvPowerSeries.map L.subtype) * (literalClosedRetractCoefficientBigHomotopy21 r).val -
      twist (-1) ((literalClosedRetractCoefficientBigHomotopy21 r).val *
        dQ.D.map (MvPowerSeries.map L.subtype)) =
      (literalClosedRetractCoefficientDefectRaw21 arrows).map (MvPowerSeries.map L.subtype) := by
  let ψ := algebraMap k (MvPowerSeries I k)
  have hw : (literalClosedRetractCoefficientBigHomotopy21 r).val =
      raw ψ (q:=Q) (r:=Q) (n:=(-1)) r.homotopy :=
    literalMatrixToSlot_val31 ψ Q Q (-1) r.homotopy
  rw [dQ.read,hw,literalClosedRetractCoefficientDefectRaw_read21 arrows]
  exact (literalClosedGradedRetractRows_valid21 ψ r).retractBoundary

#print axioms literalClosedRetractCoefficientBigHomotopy21
#print axioms literalClosedRetractCoefficientSignedWitness21

end HigherReconstruction.PointRecovery.Morita.Z2
end
