import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientSignedWitness21
import HigherReconstruction.DiagonalBRTVLiteralFunctionalBoundary21

/-! Reflect the one selected boundary without changing its two
descended arrows, its labels, or the original small differential. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} {I : Type v} [Field k]
variable {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
variable {Q T : Label F} {n : ℤ}

private abbrev retractCoeffBoundaryTable21 (k : Type u) [Field k]
    (F : MvPowerSeries I k) := (literal (algebraMap k (MvPowerSeries I k)) F).dg

theorem literalClosedRetractCoefficientBoundary21
    {dQ : LiteralTreeCoefficientFactor21 Q.down L f}
    {dT : LiteralTreeCoefficientFactor21 T.down L f}
    {r : (retractCoeffBoundaryTable21 k F).FiniteClosedGradedRetract21 Q T n}
    (arrows : LiteralClosedRetractCoefficientArrows21 dQ dT r) :
    ∃ h : ((retractCoeffBoundaryTable21 L f.val).hom
      (literalTreeChosenFactorLabel21 dQ) (literalTreeChosenFactorLabel21 dQ)).X (-1),
      ((retractCoeffBoundaryTable21 L f.val).hom
        (literalTreeChosenFactorLabel21 dQ) (literalTreeChosenFactorLabel21 dQ)).d (-1) h =
      (retractCoeffBoundaryTable21 L f.val).m (neg_add_cancel n) arrows.proj.val arrows.inc.val -
        (retractCoeffBoundaryTable21 L f.val).id (literalTreeChosenFactorLabel21 dQ) := by
  letI : Algebra L k := L.subtype.toAlgebra
  let q0 := literalTreeChosenFactorLabel21 dQ
  let w : q0.down.size.entries q0.down.size (MvPowerSeries I k) (-1) :=
    literalClosedRetractCoefficientBigHomotopy21 r
  exact literalFunctionalBoundary_reflect21 (k:=L) (K:=k) (I:=I) (F:=f.val)
    q0 q0 (-1) (literalClosedRetractCoefficientDefect21 arrows) w
    (literalClosedRetractCoefficientSignedWitness21 arrows)

#print axioms literalClosedRetractCoefficientBoundary21

end HigherReconstruction.PointRecovery.Morita.Z2
end
