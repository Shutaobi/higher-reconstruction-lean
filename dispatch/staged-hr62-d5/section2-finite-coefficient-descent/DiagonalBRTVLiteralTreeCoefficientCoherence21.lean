import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientArrows21

/-! Adjacent literal tree packets over one fixed coefficient field and
one fixed lifted potential choose the very same label when they lift the
same original factor. This is coefficient reflection, not a descent
existence theorem. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2

universe u v
variable {k : Type u} {I : Type v} [Field k]
variable {F : MvPowerSeries I k} {Q : Factor (MvPowerSeries I k) F}
variable {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}

theorem literalTreeCoefficientFactor_unique21
    (d e : LiteralTreeCoefficientFactor21 Q L f) : d = e := by
  have hD : d.D = e.D :=
    LiteralTreeCoefficientFactor21.matrixCoefficient_injective21 (L := L)
      (d.read.trans e.read.symm)
  cases d
  cases e
  cases hD
  rfl

theorem literalTreeChosenFactorLabel_coherent21
    (d e : LiteralTreeCoefficientFactor21 Q L f) :
    literalTreeChosenFactorLabel21 d = literalTreeChosenFactorLabel21 e :=
  congrArg (fun z : LiteralTreeCoefficientFactor21 Q L f => literalTreeChosenFactorLabel21 z)
    (literalTreeCoefficientFactor_unique21 d e)

#print axioms literalTreeCoefficientFactor_unique21
#print axioms literalTreeChosenFactorLabel_coherent21

end HigherReconstruction.PointRecovery.Morita.Z2
