import HigherReconstruction.DiagonalBRTVFrozenPrintedP0FoldEntry31

/-! Compatibility of the same original PV augmentation with the actual
printed primitive inclusion, across the Fold/entry coker coordinates.
This is an equality of actual R-linear maps, before H⁰. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
local notation "Pₚ" => (frozenPrintedPrimitiveMF31 A)
local notation "K₀" => (point A.normalized.chart.hb)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

def frozenPrintedEntryAlphaR31 : ((Source.presentation A e).entryCok (Z2.fold K₀)).M →ₗ[R] (Coh.residue R).M :=
  ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb).comp
    ((Source.presentation A e).isoCok K₀).symm.toLinearMap

omit [IsLocalRing R] in
theorem frozenPrintedEntryAlphaIncR31 :
    (frozenPrintedEntryAlphaR31 e).comp
      (((Source.presentation A e).onLiteralClosedCoker31 (frozenPrintedEntryInc31 A)).comp ((Source.presentation A e).isoCok Pₚ).toLinearMap) =
        ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb).comp
          (frozenPrintedP0IncR31 e) := by
  rw [← frozenPrintedEntryInc_natural31 e]
  apply LinearMap.ext
  intro x
  change ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb)
    (((Source.presentation A e).isoCok K₀).symm (((Source.presentation A e).isoCok K₀) (frozenPrintedP0IncR31 e x))) =
      ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb) (frozenPrintedP0IncR31 e x)
  exact congrArg ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb)
    (((Source.presentation A e).isoCok K₀).symm_apply_apply (frozenPrintedP0IncR31 e x))

#print axioms frozenPrintedEntryAlphaR31
#print axioms frozenPrintedEntryAlphaIncR31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
