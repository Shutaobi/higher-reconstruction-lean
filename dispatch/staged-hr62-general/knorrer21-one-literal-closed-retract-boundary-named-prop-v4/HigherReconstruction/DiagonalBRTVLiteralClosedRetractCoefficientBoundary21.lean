import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientBoundaryCertificate21

/-! The same original existential boundary, expressed using the
definitionally identical abstract-table proposition and native
defect. No representation or reflector is re-elaborated here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} {I : Type v} [Field k]
variable {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
variable {Q T : Label F} {n : ℤ}
variable {dQ : LiteralTreeCoefficientFactor21 Q.down L f}
variable {dT : LiteralTreeCoefficientFactor21 T.down L f}
variable {r : (literalCoeffRetractTable21 k F).FiniteClosedGradedRetract21 Q T n}

theorem literalClosedRetractCoefficientBoundary21
    (arrows : LiteralClosedRetractCoefficientArrows21 dQ dT r) :
    (literalCoeffRetractTable21 L f.val).DegreeMinusOneBoundary21
      (literalTreeChosenFactorLabel21 dQ) (literalClosedRetractCoefficientDefect21 arrows) :=
  (literalClosedRetractCoefficientBoundaryCertificate21 arrows).reflect21

#print axioms literalClosedRetractCoefficientBoundary21
end HigherReconstruction.PointRecovery.Morita.Z2
end
