import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0SupportedThrough31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0RawFoldClasses31

/-! The original primitive is also an object of the same original chart
support. Pull the already checked target membership back along the
same through route and same two specified carries. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
attribute [local irreducible] Source.presentation
variable (p : Fibre.ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R)
    (F:=A.normalized.potential) (Source.presentation A e))

def canonicalPrintedP0ChartLabel31 : A.normalized.chart.geometry.Obj := by
  let U := actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz p
  have h := canonicalPrintedP0ConstructedThrough_carries31 e nz p
  exact ⟨frozenPrintedPrimitiveMF31 A, Slice.from_hull
    (((U.through nz).hull_iff (U.marks nz) h).mpr (canonicalPrintedP0_inSupported31 e nz))⟩

abbrev canonicalPrintedP0ChartIncClass31 :
    (⟨canonicalPrintedP0ChartLabel31 e nz p⟩ : Table.OriginalHZeroObj31 A.normalized.chart.geometry.dg)
      ⟶ ⟨A.normalized.chart.Kpoint⟩ :=
  Table.degreeZero (canonicalPrintedP0RawIncCycle31 A)

abbrev canonicalPrintedP0ChartRetClass31 :
    (⟨A.normalized.chart.Kpoint⟩ : Table.OriginalHZeroObj31 A.normalized.chart.geometry.dg)
      ⟶ ⟨canonicalPrintedP0ChartLabel31 e nz p⟩ :=
  Table.degreeZero (canonicalPrintedP0RawRetCycle31 A)

#print axioms canonicalPrintedP0ChartLabel31
#print axioms canonicalPrintedP0ChartIncClass31
#print axioms canonicalPrintedP0ChartRetClass31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
