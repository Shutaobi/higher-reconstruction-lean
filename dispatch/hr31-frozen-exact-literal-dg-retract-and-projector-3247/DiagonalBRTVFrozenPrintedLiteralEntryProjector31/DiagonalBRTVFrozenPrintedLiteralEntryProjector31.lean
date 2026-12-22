import HigherReconstruction.DiagonalBRTVFrozenPrintedLiteralEntryRetInc31

/-! The native original printed projector is strictly idempotent before
the quotient. Its stable image can instead be homotopy idempotent. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper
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

def frozenPrintedLiteralEntryProjector31 : (Tₘ).ZMap Lₖ Lₖ 0 :=
  (Tₘ).zcomp (zero_add (0:ℤ)) (frozenPrintedEntryInc31 A) (frozenPrintedEntryRet31 A)

theorem frozenPrintedLiteralEntryProjector_idempotent31 :
    (Tₘ).m (zero_add (0:ℤ)) (frozenPrintedLiteralEntryProjector31 A).val
        (frozenPrintedLiteralEntryProjector31 A).val =
      (frozenPrintedLiteralEntryProjector31 A).val := by
  let e : (0:ℤ)+0=0 := zero_add 0
  let j := frozenPrintedEntryInc31 A
  let p := frozenPrintedEntryRet31 A
  let q := (Tₘ).m e j.val p.val
  change (Tₘ).m e q q = q
  calc
    _ = (Tₘ).m e j.val ((Tₘ).m e p.val q) := (Tₘ).assoc e e j.val p.val q
    _ = (Tₘ).m e j.val ((Tₘ).m e ((Tₘ).m e p.val j.val) p.val) :=
      congrArg ((Tₘ).m e j.val) ((Tₘ).assoc e e p.val j.val p.val).symm
    _ = _ := by
      rw [frozenPrintedLiteralEntryRetInc31 A, ((Tₘ).unit p.val).1]

#print axioms frozenPrintedLiteralEntryProjector31
#print axioms frozenPrintedLiteralEntryProjector_idempotent31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
