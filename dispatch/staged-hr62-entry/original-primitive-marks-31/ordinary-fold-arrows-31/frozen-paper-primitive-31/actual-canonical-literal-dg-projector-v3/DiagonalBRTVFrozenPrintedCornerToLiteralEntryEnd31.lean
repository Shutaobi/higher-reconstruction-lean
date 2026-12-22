import HigherReconstruction.DiagonalBRTVFrozenPrintedLiteralEntryEnd31
import HigherReconstruction.DiagonalFrozenActualPrintedP0End31
import HigherReconstruction.HHBarCharDGCornerComp

/-! The calculated original E11 corner maps by a genuine dg
quasi-isomorphism directly into End of the actual literal MF primitive.
No quotient or H⁰ equivalence is used to supply the dg map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries DiagonalDGA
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


def frozenPrintedCornerToLiteralEntryEnd31 :
    Morphism (RingHom.id k) (A.normalized.blocks.frozenP031 A.normalized.chart.ad).algebra
      (frozenPrintedLiteralEntryEnd31 A) :=
  let E := A.normalized.blocks.frozenP0ActualEndIso31
    A.normalized.chart.hb A.normalized.chart.ad
  HigherReconstruction.Characteristic.Corner.Arrows.thenMap E.symm.arrow (frozenPrintedProbeLiteralEntryEndMap31 A)

theorem frozenPrintedCornerToLiteralEntryEnd_quasi31 :
    DiagonalTower.Quasi (frozenPrintedCornerToLiteralEntryEnd31 A).f :=
  let E := A.normalized.blocks.frozenP0ActualEndIso31
    A.normalized.chart.hb A.normalized.chart.ad
  HigherReconstruction.Characteristic.Corner.Arrows.compose _ _ E.symm.quasi (frozenPrintedProbeLiteralEntryEndMap_quasi31 A)

theorem frozenPrintedCornerLiteralEntryEnd_local31 :
    IsLocalRing (H0 (frozenPrintedLiteralEntryEnd31 A)) := by
  letI : IsLocalRing (H0 (A.normalized.blocks.frozenP031 A.normalized.chart.ad).algebra) :=
    A.normalized.blocks.frozenP0_local31 A.normalized.chart.ad
      A.normalized.normal A.normalized.chart.clean.2
  let g := Zigzag.right (frozenPrintedCornerToLiteralEntryEnd31 A)
    (frozenPrintedCornerToLiteralEntryEnd_quasi31 A)
  obtain ⟨q⟩ := g.viaH0
  exact PointRecovery.Corner.via_local q

#print axioms frozenPrintedCornerToLiteralEntryEnd31
#print axioms frozenPrintedCornerToLiteralEntryEnd_quasi31
#print axioms frozenPrintedCornerLiteralEntryEnd_local31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
