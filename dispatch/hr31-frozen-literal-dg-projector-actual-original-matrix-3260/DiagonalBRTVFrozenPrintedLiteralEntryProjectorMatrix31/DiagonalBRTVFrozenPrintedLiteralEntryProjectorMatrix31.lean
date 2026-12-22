import HigherReconstruction.DiagonalBRTVFrozenPrintedLiteralEntryProjector31
import HigherReconstruction.DiagonalFrozenActualPrintedP0Projector31

/-! Read the verified strict literal matrix projector as the exact
printed product of E11 factors, not as an arbitrary idempotent. -/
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


theorem frozenPrintedLiteralEntryProjector_proj_matrix31 :
    Z2.raw (algebraMap k (P k I)) (q:=Lₖ) (r:=Lₖ) (n:=0)
      (frozenPrintedLiteralEntryProjector31 A).val =
      Z2.matrix (frozenPrintedPrimitiveSplit31 A).proj := by
  let S := frozenPrintedPrimitiveSplit31 A
  let G := (Z2.entryMap (algebraMap k (P k I)) A.normalized.potential).arrow
  have h : (G.f K₀ K₀).app 0 S.proj = (frozenPrintedLiteralEntryProjector31 A).val :=
    G.mul (zero_add (0:ℤ)) S.inn S.out
  rw [← h]
  change Z2.matrix (Z2.replaceAr K₀ K₀ 0 S.proj) = Z2.matrix S.proj
  exact Z2.change_read S.proj

def frozenPrintedLiteralE11Ar31 : Ar K₀ K₀ 0 :=
  ⟨A.normalized.blocks.project (fun _ => false), by
    rw [← A.normalized.blocks.frozenP0Split_projector31 A.normalized.chart.hb]
    exact (frozenPrintedPrimitiveSplit31 A).proj.property⟩

theorem frozenPrintedLiteralE11Ar_eq31 :
    (frozenPrintedPrimitiveSplit31 A).proj = frozenPrintedLiteralE11Ar31 A :=
  Subtype.ext (A.normalized.blocks.frozenP0Split_projector31 A.normalized.chart.hb)

theorem frozenPrintedLiteralEntryProjector_E11_matrix31 :
    Z2.raw (algebraMap k (P k I)) (q:=Lₖ) (r:=Lₖ) (n:=0)
      (frozenPrintedLiteralEntryProjector31 A).val = Z2.matrix (frozenPrintedLiteralE11Ar31 A) :=
  (frozenPrintedLiteralEntryProjector_proj_matrix31 A).trans
    (congrArg Z2.matrix (frozenPrintedLiteralE11Ar_eq31 A))

#print axioms frozenPrintedLiteralEntryProjector_proj_matrix31
#print axioms frozenPrintedLiteralE11Ar_eq31
#print axioms frozenPrintedLiteralEntryProjector_E11_matrix31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
