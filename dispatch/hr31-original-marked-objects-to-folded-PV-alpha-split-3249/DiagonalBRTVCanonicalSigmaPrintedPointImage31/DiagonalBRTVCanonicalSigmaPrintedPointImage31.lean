import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedFunctor31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedWholeResidueIso31

/-! Under the actual Σ, the original literal whole factorization is
mapped to its folded cokernel. Its identification with the same
canonical residue is the checked PV even-projection arrow, not a new
arbitrary choice of an isomorphism. -/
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
local notation "Cϟ" => (Table.OriginalHZeroObj31 (Qϟ).model.dg)
local notation "qϟ" => (canonicalPrintedRefQ31 k R)

def canonicalSigmaPrintedPointImageIso31 (nz : A.potential ≠ 0) :
    (canonicalSigmaPrintedFunctor31 e nz).obj (⟨Lₖ⟩ : Cₘ) ≅
      (qϟ).obj ⟨Coh.residue R⟩ :=
  actualSYReferenceFoldedPVIso31 k (Source.presentation A e)
    A.normalized.chart.h A.normalized.chart.hb (A.preserves_nonzero nz)

abbrev canonicalSigmaPrintedPVEntryArrow31 :
    (⟨Eₖ⟩ : OriginalCohCat31 R) ⟶ ⟨Coh.residue R⟩ :=
  (Source.presentation A e).foldedPVEntryArrow31 A.normalized.chart.h A.normalized.chart.hb

theorem canonicalSigmaPrintedPointImageIso_hom31 (nz : A.potential ≠ 0) :
    (canonicalSigmaPrintedPointImageIso31 e nz).hom =
      (qϟ).map (canonicalSigmaPrintedPVEntryArrow31 e) :=
  actualSYReferenceFoldedPVIso_hom31 k (Source.presentation A e)
    A.normalized.chart.h A.normalized.chart.hb (A.preserves_nonzero nz)

#print axioms canonicalSigmaPrintedPointImageIso31
#print axioms canonicalSigmaPrintedPointImageIso_hom31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
