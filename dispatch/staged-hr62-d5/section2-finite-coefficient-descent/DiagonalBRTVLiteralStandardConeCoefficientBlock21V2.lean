import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientArrows21
import HigherReconstruction.DiagonalBRTVLiteralStandardConeOfClosed21

/-! Read the actual standard-cone differential over the chosen
coefficient field, in the unchanged target-then-shifted-source order.
The two closed arrows are already related by their literal matrices. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {I : Type v}
  {F : MvPowerSeries I k} {L : Subfield k}
  {f : LiteralTreeLiftedPotential21 F L} {Q T : Label F}
  (dQ : LiteralTreeCoefficientFactor21 Q.down L f)
  (dT : LiteralTreeCoefficientFactor21 T.down L f)

private abbrev stdConeCoeffTable21 (k : Type u) [Field k]
    (F : MvPowerSeries I k) := (literal (algebraMap k (MvPowerSeries I k)) F).dg

variable (c : (stdConeCoeffTable21 k F).ZMap Q T 0)
  (c₀ : (stdConeCoeffTable21 L f.val).ZMap
    (literalTreeChosenFactorLabel21 dQ) (literalTreeChosenFactorLabel21 dT) 0)

theorem literalStandardConeCoefficientBlock_read21
    (hc : (literalClosedMatrix21 (algebraMap L (MvPowerSeries I L)) c₀).map
      (MvPowerSeries.map L.subtype) =
      literalClosedMatrix21 (algebraMap k (MvPowerSeries I k)) c) :
    ((literalStandardConeOfClosed21 (algebraMap L (MvPowerSeries I L)) c₀).down.D).map
      (MvPowerSeries.map L.subtype) =
    (literalStandardConeOfClosed21 (algebraMap k (MvPowerSeries I k)) c).down.D := by
  let s := MvPowerSeries.map (σ:=I) L.subtype
  let b := literalClosedMatrix21 (algebraMap k (MvPowerSeries I k)) c
  let b₀ := literalClosedMatrix21 (algebraMap L (MvPowerSeries I L)) c₀
  change (Matrix.fromBlocks dT.D b₀ 0 (-dQ.D)).map s =
    Matrix.fromBlocks T.down.D b 0 (-Q.down.D)
  apply Matrix.ext
  rintro (i | i) (j | j)
  · exact congrArg (fun M : Matrix T.down.size.idx T.down.size.idx
        (MvPowerSeries I k) => M i j) dT.read
  · exact congrArg (fun M : Matrix T.down.size.idx Q.down.size.idx
        (MvPowerSeries I k) => M i j) hc
  · exact map_zero s
  · have e : s (dQ.D i j) = Q.down.D i j :=
      congrArg (fun M : Matrix Q.down.size.idx Q.down.size.idx
        (MvPowerSeries I k) => M i j) dQ.read
    exact (map_neg s (dQ.D i j)).trans (congrArg (fun a : MvPowerSeries I k => -a) e)

def literalStandardConeCoefficientFactor21
    (hc : (literalClosedMatrix21 (algebraMap L (MvPowerSeries I L)) c₀).map
      (MvPowerSeries.map L.subtype) =
      literalClosedMatrix21 (algebraMap k (MvPowerSeries I k)) c) :
    LiteralTreeCoefficientFactor21
      (literalStandardConeOfClosed21 (algebraMap k (MvPowerSeries I k)) c).down L f :=
  let C₀ := literalStandardConeOfClosed21 (algebraMap L (MvPowerSeries I L)) c₀
  ⟨C₀.down.D,literalStandardConeCoefficientBlock_read21 dQ dT c c₀ hc,
    C₀.down.odd,C₀.down.square⟩

theorem literalStandardConeCoefficientFactor_label21
    (hc : (literalClosedMatrix21 (algebraMap L (MvPowerSeries I L)) c₀).map
      (MvPowerSeries.map L.subtype) =
      literalClosedMatrix21 (algebraMap k (MvPowerSeries I k)) c) :
    literalTreeChosenFactorLabel21
      (literalStandardConeCoefficientFactor21 dQ dT c c₀ hc) =
      literalStandardConeOfClosed21 (algebraMap L (MvPowerSeries I L)) c₀ := rfl

#print axioms literalStandardConeCoefficientBlock_read21
#print axioms literalStandardConeCoefficientFactor21
#print axioms literalStandardConeCoefficientFactor_label21
end HigherReconstruction.PointRecovery.Morita.Z2
end
