import HigherReconstruction.DiagonalBRTVFrozenPrintedLiteralEntryEndsAcrossChart31
import HigherReconstruction.DiagonalBRTVComparisonAtPrintedPointEligible31
import HigherReconstruction.DiagonalBRTVOnPerfect

/-! The same supported cross-chart route as the manuscript's printed
endpoint, with the exact dg End zigzag as its output. The two actual
comparison inputs at the printed point remain explicit, as does the
given OnPerfect comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries DiagonalDGA
open Axis.Residual
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch Characteristic.Upper
open Axis.MatrixBar.FirstJet
universe u v
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] (A : Split k I D)
set_option maxHeartbeats 850000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000
local notation "Pₚ" => (frozenPrintedPrimitiveMF31 A)
local notation "K₀" => (point A.normalized.chart.hb)
local notation "Lₚ" => (frozenPrintedPartLabel31 A)
local notation "Lₖ" => (frozenPrintedWholeLabel31 A)
local notation "Tₘ" => (canonicalSigmaPrintedInputTable31 A)


universe w
variable {I' : Type u} [Fintype I'] [DecidableEq I'] {D' : Type w} [Fintype D']
variable (B : Split k I' D')


variable {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra k R₀] [_root_.Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
  {e : R₀ ≃ₐ[k] Hyp A.potential} {e' : R₁ ≃ₐ[k] Hyp B.potential}
  {S : Singularity k R₀} {T : Singularity k R₁}

theorem frozenPrintedLiteralEntryEndsOfSupported31 (H : Hoch.Uniform.{u,u} k)
    {nz : A.potential ≠ 0} {nz' : B.potential ≠ 0}
    (U : Singularity.ComparisonAtPrintedPoint31 A e S nz)
    (V : Singularity.ComparisonAtPrintedPoint31 B e' T nz')
    (p : OnPerfect S.supported T.supported) :
    Zigzag (frozenPrintedLiteralEntryEnd31 A) (frozenPrintedLiteralEntryEnd31 B) :=
  frozenPrintedLiteralEntryEndsAcrossChartRoute31 A B H
    ((U.restrict31.some.trans (p.descend U.eligible31 V.eligible31)).trans V.restrict31.some.symm)

#print axioms frozenPrintedLiteralEntryEndsOfSupported31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
