import HigherReconstruction.DiagonalBRTVActualSYChartSupportedHZero31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0ChartLabel31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0TauArrowImages31

/-! Explicitly apply the two actual full table object types before
packaging their four selected labels and the fixed composite functors. -/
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
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)

abbrev canonicalPrintedSupportChartHZero31 (A : Split k I D) :=
  Table.OriginalHZeroObj31 A.normalized.chart.geometry.dg

abbrev canonicalPrintedSupportResidueHZero31 (k R : Type u) [Field k]
    [CommRing R] [Algebra k R] [IsLocalRing R] :=
  Table.OriginalHZeroObj31 (actualSYReferenceSingularity31 k (R:=R)).supported.dg

abbrev canonicalPrintedSupportPrimitiveSource31 : canonicalPrintedSupportChartHZero31 A :=
  ⟨canonicalPrintedP0ChartLabel31 e nz p⟩

abbrev canonicalPrintedSupportPointSource31 (A : Split k I D) :
    canonicalPrintedSupportChartHZero31 A :=
  ⟨A.normalized.chart.Kpoint⟩

abbrev canonicalPrintedSupportPrimitiveTarget31 : canonicalPrintedSupportResidueHZero31 k R :=
  ⟨canonicalPrintedP0SupportedLabel31 e nz⟩

abbrev canonicalPrintedSupportPointTarget31 (k R : Type u) [Field k]
    [CommRing R] [Algebra k R] [IsLocalRing R] :
    canonicalPrintedSupportResidueHZero31 k R :=
  ⟨Singularity.supportedResidueLabel31 (actualSYReferenceSingularity31 k (R:=R))⟩

abbrev canonicalPrintedSupportHZeroInclusion31 (k R : Type u) [Field k]
    [CommRing R] [Algebra k R] [IsLocalRing R] :
    canonicalPrintedSupportResidueHZero31 k R ⥤ canonicalSigmaPrintedHZeroTarget31 k R :=
  Singularity.Comparison.originalResidueHZeroInclusion31
    (actualSYReferenceSingularity31 k (R:=R))

abbrev canonicalPrintedSupportTauHZero31 :
    Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A) ⥤
      canonicalSigmaPrintedHZeroTarget31 k R :=
  (p.cokerRoute31 (Source.regular_fibre A nz)).originalHZeroEquiv31.functor

abbrev canonicalPrintedSupportAmbientHZero31 :
    canonicalPrintedSupportChartHZero31 A ⥤ canonicalSigmaPrintedHZeroTarget31 k R :=
  canonicalPrintedSupportHZeroFunctor31 A e nz p ⋙ canonicalPrintedSupportHZeroInclusion31 k R

abbrev canonicalPrintedSupportFoldTauHZero31 :
    canonicalPrintedSupportChartHZero31 A ⥤ canonicalSigmaPrintedHZeroTarget31 k R :=
  Singularity.Comparison.originalChartHZeroInclusion31 A ⋙
    ((ordinary A.normalized.potential).includeFree.originalHZeroFunctor31 ⋙
      canonicalPrintedSupportTauHZero31 e nz p)

abbrev canonicalPrintedSupportIncHZero31 :
    canonicalPrintedSupportPrimitiveTarget31 e nz ⟶ canonicalPrintedSupportPointTarget31 k R :=
  canonicalPrintedSupportedP0Inc31 e nz

abbrev canonicalPrintedSupportRetHZero31 :
    canonicalPrintedSupportPointTarget31 k R ⟶ canonicalPrintedSupportPrimitiveTarget31 e nz :=
  canonicalPrintedSupportedP0Ret31 e nz

#print axioms canonicalPrintedSupportPrimitiveSource31
#print axioms canonicalPrintedSupportPrimitiveTarget31
#print axioms canonicalPrintedSupportAmbientHZero31
#print axioms canonicalPrintedSupportFoldTauHZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
