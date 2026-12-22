import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedPointImage31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedPartImage31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedInc31

/-! The actual ordinary composite: first the exact primitive-coker
coordinate, then literal Σ(i), then the exact folded PV iso. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000
variable [IsLocalRing R]
local notation "Lₚ" => (frozenPrintedPartLabel31 A)
local notation "Lₖ" => (frozenPrintedWholeLabel31 A)
local notation "Eₚ" => (canonicalSigmaPrintedPartEntry31 e)
local notation "Eₖ" => (canonicalSigmaPrintedWholeEntry31 e)
local notation "Qϟ" => (canonicalSigmaPrintedReference31 k R)
local notation "Tₘ" => (canonicalSigmaPrintedInputTable31 A)
local notation "Cₘ" => (Table.OriginalHZeroObj31 (Tₘ))
local notation "Cϟ" => (canonicalSigmaPrintedHZeroTarget31 k R)
local notation "qϟ" => (canonicalSigmaPrintedProjection31 k R)


def canonicalSigmaPrintedAlphaIncComposite31 (nz : A.potential ≠ 0) :
    (qϟ).obj ⟨rawFrozenPrintedPartCoh31 e⟩ ⟶ (qϟ).obj ⟨Coh.residue R⟩ :=
  ((canonicalSigmaPrintedPartImageIso31 e nz).inv ≫
    (show (qϟ).obj ⟨Eₚ⟩ ⟶ (qϟ).obj ⟨Eₖ⟩ from canonicalSigmaPrintedInc31 e nz)) ≫
      (canonicalSigmaPrintedPointImageIso31 e nz).hom

abbrev canonicalSigmaPrintedIncCokerArrow31 :
    (⟨Eₚ⟩ : OriginalCohCat31 R) ⟶ ⟨Eₖ⟩ :=
  (Source.presentation A e).onLiteralClosedCoker31 (frozenPrintedEntryInc31 A)

theorem canonicalSigmaPrintedAlphaIncComposite_coker31 (nz : A.potential ≠ 0) :
    canonicalSigmaPrintedAlphaIncComposite31 e nz =
      ((qϟ).map (canonicalSigmaPrintedPartCokerCoordinates31 e).hom ≫
        (qϟ).map (canonicalSigmaPrintedIncCokerArrow31 e)) ≫
          (qϟ).map (canonicalSigmaPrintedPVEntryArrow31 e) := by
  unfold canonicalSigmaPrintedAlphaIncComposite31
  rw [canonicalSigmaPrintedPartImageIso_inv31, canonicalSigmaPrintedPointImageIso_hom31]
  exact congrArg (fun f : (qϟ).obj ⟨Eₚ⟩ ⟶ (qϟ).obj ⟨Eₖ⟩ =>
    ((qϟ).map (canonicalSigmaPrintedPartCokerCoordinates31 e).hom ≫ f) ≫
      (qϟ).map (canonicalSigmaPrintedPVEntryArrow31 e)) (canonicalSigmaPrintedInc_read31 e nz)

#print axioms canonicalSigmaPrintedAlphaIncComposite31
#print axioms canonicalSigmaPrintedAlphaIncComposite_coker31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
