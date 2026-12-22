import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedFunctorMarks31

/-! The two exact closed cycles of the original printed split in the
actual free table, before applying any comparison functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper Axis.MatrixBar.FirstJet
universe u v
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] (A : Split k I D)
private abbrev printedP0RawFreeTable31 := (free A.normalized.potential).dg
local notation "L" => printedP0RawFreeTable31 A
local notation "Pₚ" => frozenPrintedPrimitiveMF31 A
local notation "Kₖ" => point A.normalized.chart.hb

def canonicalPrintedP0RawIncCycle31 : (L).ZMap (Pₚ) (Kₖ) 0 :=
  let s := frozenPrintedPrimitiveSplit31 A
  ⟨s.inn,s.di⟩

def canonicalPrintedP0RawRetCycle31 : (L).ZMap (Kₖ) (Pₚ) 0 :=
  let s := frozenPrintedPrimitiveSplit31 A
  ⟨s.out,s.do'⟩

#print axioms canonicalPrintedP0RawIncCycle31
#print axioms canonicalPrintedP0RawRetCycle31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
