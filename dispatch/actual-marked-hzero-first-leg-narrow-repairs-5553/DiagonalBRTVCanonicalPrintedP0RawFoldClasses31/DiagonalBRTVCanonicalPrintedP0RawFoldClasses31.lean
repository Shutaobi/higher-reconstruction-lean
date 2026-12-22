import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedFunctorMarks31
import HigherReconstruction.DiagonalBRTVActualSYCanonicalConstructedProjectiveSupport31

/-! The raw first leg of the original comparison reads the literal
two degree-zero entry classes from the exact frozen closed split,
at the already chosen objects. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper Axis.MatrixBar.FirstJet
universe u v
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] (A : Split k I D)
private abbrev printedP0RawFreeTable31 := (free A.normalized.potential).dg
private abbrev printedP0RawFoldRoute31 :=
  (ordinary A.normalized.potential).raw (Source.splitClosed A)

local notation "L" => printedP0RawFreeTable31 A
local notation "Pₚ" => frozenPrintedPrimitiveMF31 A
local notation "Kₖ" => point A.normalized.chart.hb
local notation "R₀" => printedP0RawFoldRoute31 A

def canonicalPrintedP0RawIncCycle31 : (L).ZMap (Pₚ) (Kₖ) 0 :=
  let s := frozenPrintedPrimitiveSplit31 A
  ⟨s.inn,s.di⟩

def canonicalPrintedP0RawRetCycle31 : (L).ZMap (Kₖ) (Pₚ) 0 :=
  let s := frozenPrintedPrimitiveSplit31 A
  ⟨s.out,s.do'⟩

theorem canonicalPrintedP0RawFoldIncClass31 :
    ((R₀).originalHZeroEquiv31.functor).map
      (show (⟨Pₚ⟩ : Table.OriginalHZeroObj31 (L)) ⟶ ⟨Kₖ⟩ from
        Table.degreeZero (canonicalPrintedP0RawIncCycle31 A)) =
      canonicalSigmaPrintedIncClass31 A :=
  rfl

theorem canonicalPrintedP0RawFoldRetClass31 :
    ((R₀).originalHZeroEquiv31.functor).map
      (show (⟨Kₖ⟩ : Table.OriginalHZeroObj31 (L)) ⟶ ⟨Pₚ⟩ from
        Table.degreeZero (canonicalPrintedP0RawRetCycle31 A)) =
      canonicalSigmaPrintedRetClass31 A :=
  rfl

#print axioms canonicalPrintedP0RawIncCycle31
#print axioms canonicalPrintedP0RawRetCycle31
#print axioms canonicalPrintedP0RawFoldIncClass31
#print axioms canonicalPrintedP0RawFoldRetClass31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
