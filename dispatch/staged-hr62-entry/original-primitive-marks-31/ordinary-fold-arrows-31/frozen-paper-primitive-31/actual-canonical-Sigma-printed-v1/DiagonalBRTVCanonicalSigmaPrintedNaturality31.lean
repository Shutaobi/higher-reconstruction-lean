import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedArrows31

/-! The two actual printed primitive arrows agree after the very same
Fold/entry coker coordinates. These are genuine ordinary-arrow squares
for canonical q and Sigma, not assumptions on an arbitrary old S. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
local notation "F₀" => (A.normalized.potential)
local notation "Pₚ" => (frozenPrintedPrimitiveMF31 A)
local notation "K₀" => (point A.normalized.chart.hb)
local notation "Eₚ" => ((Source.presentation A e).entryCok (Z2.fold Pₚ))
local notation "Eₖ" => ((Source.presentation A e).entryCok (Z2.fold K₀))
local notation "Sϟ" => (actualSYReferenceSingularity31 k (R:=R))
set_option maxHeartbeats 1200000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000

local notation "Cₚ" => (rawFrozenPrintedPartCoh31 e)
local notation "Cₖ" => (rawFrozenPrintedWholeCoh31 e)

theorem canonicalSigmaPrintedInc_natural31 (nz : A.potential ≠ 0) :
    (Sϟ).model.dg.comp (zero_add (0:ℤ))
        ((Sϟ).coh.fromMap (M:=Cₖ) (N:=Eₖ) ((Source.presentation A e).isoCok K₀).toLinearMap)
        ((Sϟ).coh.fromMap (M:=Cₚ) (N:=Cₖ) (frozenPrintedP0IncR31 e)) =
      (Sϟ).model.dg.comp (zero_add (0:ℤ))
        (canonicalSigmaPrintedInc31 e nz)
        ((Sϟ).coh.fromMap (M:=Cₚ) (N:=Eₚ) ((Source.presentation A e).isoCok Pₚ).toLinearMap) := by
  rw [canonicalSigmaPrintedInc_read31, ← (Sϟ).coh.mul, ← (Sϟ).coh.mul]
  exact congrArg ((Sϟ).coh.fromMap (M:=Cₚ) (N:=Eₖ)) (frozenPrintedEntryInc_natural31 e)

theorem canonicalSigmaPrintedRet_natural31 (nz : A.potential ≠ 0) :
    (Sϟ).model.dg.comp (zero_add (0:ℤ))
        ((Sϟ).coh.fromMap (M:=Cₚ) (N:=Eₚ) ((Source.presentation A e).isoCok Pₚ).toLinearMap)
        ((Sϟ).coh.fromMap (M:=Cₖ) (N:=Cₚ) (frozenPrintedP0RetR31 e)) =
      (Sϟ).model.dg.comp (zero_add (0:ℤ))
        (canonicalSigmaPrintedRet31 e nz)
        ((Sϟ).coh.fromMap (M:=Cₖ) (N:=Eₖ) ((Source.presentation A e).isoCok K₀).toLinearMap) := by
  rw [canonicalSigmaPrintedRet_read31, ← (Sϟ).coh.mul, ← (Sϟ).coh.mul]
  exact congrArg ((Sϟ).coh.fromMap (M:=Cₖ) (N:=Eₚ)) (frozenPrintedEntryRet_natural31 e)

#print axioms canonicalSigmaPrintedInc_natural31
#print axioms canonicalSigmaPrintedRet_natural31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
