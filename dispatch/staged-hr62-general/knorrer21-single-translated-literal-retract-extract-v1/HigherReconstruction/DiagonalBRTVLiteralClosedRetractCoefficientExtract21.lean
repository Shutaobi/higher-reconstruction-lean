import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientBoundary21

/-! Assemble one actual descended retract from its same two closed
coefficient arrows and its separately checked signed boundary.
No additional choice of arrows or global tree comparison is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {S : Type w}

theorem finiteClosedGradedRetract_of_minusOneBoundary21
    (C : Table.{u,v,w} k S) {X Y : S} {n : ℤ}
    (i : C.ZMap X Y n) (p : C.ZMap Y X (-n))
    (b : C.DegreeMinusOneBoundary21 X (C.m (neg_add_cancel n) p.val i.val - C.id X)) :
    ∃ r : C.FiniteClosedGradedRetract21 X Y n, r.inc = i ∧ r.proj = p := by
  obtain ⟨h,hh⟩ := b
  exact ⟨⟨i,p,h,hh⟩,rfl,rfl⟩

#print axioms finiteClosedGradedRetract_of_minusOneBoundary21
end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} {I : Type v} [Field k]
variable {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
variable {Q T : Label F} {n : ℤ}
variable {dQ : LiteralTreeCoefficientFactor21 Q.down L f}
variable {dT : LiteralTreeCoefficientFactor21 T.down L f}
variable {r : (literalCoeffRetractTable21 k F).FiniteClosedGradedRetract21 Q T n}

theorem literalClosedRetractCoefficient_extract21
    (arrows : LiteralClosedRetractCoefficientArrows21 dQ dT r) :
    ∃ small : (literalCoeffRetractTable21 L f.val).FiniteClosedGradedRetract21
      (literalTreeChosenFactorLabel21 dQ) (literalTreeChosenFactorLabel21 dT) n,
      small.inc = arrows.inc ∧ small.proj = arrows.proj :=
  Table.finiteClosedGradedRetract_of_minusOneBoundary21 (literalCoeffRetractTable21 L f.val)
    arrows.inc arrows.proj (literalClosedRetractCoefficientBoundary21 arrows)

#print axioms literalClosedRetractCoefficient_extract21
end HigherReconstruction.PointRecovery.Morita.Z2
end
