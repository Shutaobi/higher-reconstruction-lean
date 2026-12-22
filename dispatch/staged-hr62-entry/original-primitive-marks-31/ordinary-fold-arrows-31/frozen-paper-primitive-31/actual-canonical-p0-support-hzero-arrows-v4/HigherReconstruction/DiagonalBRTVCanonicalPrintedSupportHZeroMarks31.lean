import HigherReconstruction.DiagonalBRTVActualSYChartSupportedHZero31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedThroughEntryHZeroNorm31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0ChartLabel31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0TauMarks31

/-! The fixed ordinary comparison sends both specified original marked
objects to the two checked supported labels. The comparison isos are
the same normalized through components, regarded in the full cut. -/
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
local notation "a₀" => Source.regular_fibre A nz
private abbrev printedChartTauHZeroFunctor31 :=
  (p.cokerRoute31 (a₀)).originalHZeroEquiv31.functor
local notation "Hτ" => printedChartTauHZeroFunctor31 e nz p
local notation "ητ" => p.cokerEta31 (a₀)
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)
local notation "Fₛ" => canonicalPrintedSupportHZeroFunctor31 A e nz p
private abbrev printedChartHZeroSource31 := Table.OriginalHZeroObj31 A.normalized.chart.geometry.dg
private abbrev printedChartHZeroTarget31 := Table.OriginalHZeroObj31 (Srefc).supported.dg
local notation "Cₛ" => printedChartHZeroSource31 A
local notation "Dₛ" => printedChartHZeroTarget31 (k:=k) (R:=R)
private abbrev printedSupportPrimitiveSource31 : Cₛ := ⟨canonicalPrintedP0ChartLabel31 e nz p⟩
private abbrev printedSupportPointSource31 : Cₛ := ⟨A.normalized.chart.Kpoint⟩
private abbrev printedSupportPrimitiveTarget31 : Dₛ := ⟨canonicalPrintedP0SupportedLabel31 e nz⟩
private abbrev printedSupportPointTarget31 : Dₛ := ⟨Singularity.supportedResidueLabel31 (Srefc)⟩
local notation "Xₛ" => printedSupportPrimitiveSource31 e nz p
local notation "Yₛ" => printedSupportPointSource31 A
local notation "Pₛ" => printedSupportPrimitiveTarget31 e nz
local notation "Kₛ" => printedSupportPointTarget31 (k:=k) (R:=R)

def canonicalPrintedSupportP0Iso31 : (Fₛ).obj (Xₛ) ≅ Pₛ := by
  let X : Table.OriginalHZeroObj31 (free A.normalized.potential).dg :=
    ⟨frozenPrintedPrimitiveMF31 A⟩
  let m := (canonicalPrintedThroughHZeroEntryIso31 e nz p).app X ≪≫ canonicalPrintedTauP0Iso31 e nz p
  exact ⟨m.hom,m.inv,m.hom_inv_id,m.inv_hom_id⟩

def canonicalPrintedSupportPointIso31 : (Fₛ).obj (Yₛ) ≅ Kₛ := by
  let Y : Table.OriginalHZeroObj31 (free A.normalized.potential).dg :=
    ⟨point A.normalized.chart.hb⟩
  let m := (canonicalPrintedThroughHZeroEntryIso31 e nz p).app Y ≪≫ canonicalPrintedTauPointIso31 e nz p
  exact ⟨m.hom,m.inv,m.hom_inv_id,m.inv_hom_id⟩

#print axioms canonicalPrintedSupportP0Iso31
#print axioms canonicalPrintedSupportPointIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
