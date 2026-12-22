import HigherReconstruction.DiagonalBRTVCanonicalPrintedThroughHZeroNorm31
import HigherReconstruction.DiagonalBRTVMatricesRawHZeroFunctorRead31

/-! Pull apart the exact already checked through normalization at the
functor level. The written raw forward leg acts by the original entry
embedding, so the selected arrows may use its direct onH read. -/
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


def canonicalPrintedThroughHZeroEntryIso31 :
    ((actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz p).through nz).originalHZeroEquiv31.functor ≅
      ((ordinary A.normalized.potential).includeFree.originalHZeroFunctor31 ⋙ (Hτ)) :=
  canonicalPrintedThroughHZeroIso31 e nz p ≪≫
    Functor.isoWhiskerRight
      (eqToIso ((ordinary A.normalized.potential).raw_originalHZeroFunctor31 (Source.splitClosed A))) (Hτ)

#print axioms canonicalPrintedThroughHZeroEntryIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
