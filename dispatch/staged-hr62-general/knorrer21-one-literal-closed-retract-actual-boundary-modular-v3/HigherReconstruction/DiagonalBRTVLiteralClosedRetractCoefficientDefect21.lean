import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientArrows21

/-! The defect of the very same two descended arrows. Keep its
native and raw carriers separate at the original matrix labels. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} {I : Type v} [Field k]

abbrev literalCoeffRetractTable21 (k : Type u) [Field k]
    (F : MvPowerSeries I k) := (literal (algebraMap k (MvPowerSeries I k)) F).dg

variable {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
variable {Q T : Label F} {n : ℤ}
variable {dQ : LiteralTreeCoefficientFactor21 Q.down L f}
variable {dT : LiteralTreeCoefficientFactor21 T.down L f}
variable {r : (literalCoeffRetractTable21 k F).FiniteClosedGradedRetract21 Q T n}

def literalClosedRetractCoefficientDefect21
    (arrows : LiteralClosedRetractCoefficientArrows21 dQ dT r) :
    ((literalCoeffRetractTable21 L f.val).hom
      (literalTreeChosenFactorLabel21 dQ) (literalTreeChosenFactorLabel21 dQ)).X 0 :=
  (literalCoeffRetractTable21 L f.val).m (neg_add_cancel n) arrows.proj.val arrows.inc.val -
    (literalCoeffRetractTable21 L f.val).id (literalTreeChosenFactorLabel21 dQ)

def literalClosedRetractCoefficientDefectRaw21
    (arrows : LiteralClosedRetractCoefficientArrows21 dQ dT r) :
    Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L) :=
  raw (algebraMap L (MvPowerSeries I L))
    (q:=literalTreeChosenFactorLabel21 dQ) (r:=literalTreeChosenFactorLabel21 dQ) (n:=0)
    (literalClosedRetractCoefficientDefect21 arrows)

#print axioms literalClosedRetractCoefficientDefect21
#print axioms literalClosedRetractCoefficientDefectRaw21

end HigherReconstruction.PointRecovery.Morita.Z2
end
