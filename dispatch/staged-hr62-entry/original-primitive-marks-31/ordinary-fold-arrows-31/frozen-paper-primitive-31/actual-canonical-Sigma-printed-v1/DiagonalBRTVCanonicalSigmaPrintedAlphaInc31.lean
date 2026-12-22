import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedArrows31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedPVAlphaInc31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedResidueProjector31

/-! The exact printed alpha∘i read through the genuine literal Sigma
entry and the already verified folded alpha. No old S is substituted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
local notation "Pₚ" => (frozenPrintedPrimitiveMF31 A)
local notation "K₀" => (point A.normalized.chart.hb)
local notation "Cₚ" => (rawFrozenPrintedPartCoh31 e)
local notation "Cₖ" => (rawFrozenPrintedWholeCoh31 e)
local notation "Eₚ" => ((Source.presentation A e).entryCok (Z2.fold Pₚ))
local notation "Eₖ" => ((Source.presentation A e).entryCok (Z2.fold K₀))
local notation "Sϟ" => (actualSYReferenceSingularity31 k (R:=R))
set_option maxHeartbeats 1350000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000

theorem canonicalSigmaPrintedAlphaInc31 (nz : A.potential ≠ 0) :
    (Sϟ).model.dg.comp (zero_add (0:ℤ))
      (actualSYReferenceFoldedPVIso31 k (Source.presentation A e)
        A.normalized.chart.h A.normalized.chart.hb (A.preserves_nonzero nz)).hom
      ((Sϟ).model.dg.comp (zero_add (0:ℤ)) (canonicalSigmaPrintedInc31 e nz)
        ((Sϟ).coh.fromMap (M:=Cₚ) (N:=Eₚ) ((Source.presentation A e).isoCok Pₚ).toLinearMap)) =
    canonicalPrintedP0IntoResidue31 e nz := by
  have h : (actualSYReferenceFoldedPVIso31 k (Source.presentation A e)
      A.normalized.chart.h A.normalized.chart.hb (A.preserves_nonzero nz)).hom =
      (Sϟ).coh.fromMap (M:=Eₖ) (N:=Coh.residue R)
        ((Source.presentation A e).foldedPVEntryArrow31 A.normalized.chart.h A.normalized.chart.hb) :=
    actualSYReferenceFoldedPVIso_hom31 k (Source.presentation A e)
      A.normalized.chart.h A.normalized.chart.hb (A.preserves_nonzero nz)
  rw [h, canonicalSigmaPrintedInc_read31]
  exact (canonicalPrintedPVAlphaInc31 e).trans (canonicalPrintedP0IntoResidue_read31 e nz).symm

#print axioms canonicalSigmaPrintedAlphaInc31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
