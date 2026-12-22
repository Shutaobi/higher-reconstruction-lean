import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedFunctor31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedWholeResidueIso31

/-! The other endpoint of the same comparison square is the actual
parity-cokernel coordinate with the original printed primitive label. -/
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
local notation "Lₚ" => (frozenPrintedPartLabel31 A)
local notation "Lₖ" => (frozenPrintedWholeLabel31 A)
local notation "Eₚ" => (canonicalSigmaPrintedPartEntry31 e)
local notation "Eₖ" => (canonicalSigmaPrintedWholeEntry31 e)
local notation "Qϟ" => (canonicalSigmaPrintedReference31 k R)
local notation "Tₘ" => (canonicalSigmaPrintedInputTable31 A)
local notation "Cₘ" => (Table.OriginalHZeroObj31 (Tₘ))
local notation "Cϟ" => (Table.OriginalHZeroObj31 (Qϟ).model.dg)
local notation "qϟ" => (canonicalPrintedRefQ31 k R)

def canonicalSigmaPrintedPartCokerCoordinates31 :
    (⟨rawFrozenPrintedPartCoh31 e⟩ : OriginalCohCat31 R) ≅ ⟨Eₚ⟩ where
  hom := ((Source.presentation A e).isoCok (frozenPrintedPrimitiveMF31 A)).toLinearMap
  inv := ((Source.presentation A e).isoCok (frozenPrintedPrimitiveMF31 A)).symm.toLinearMap
  hom_inv_id := LinearMap.ext
    ((Source.presentation A e).isoCok (frozenPrintedPrimitiveMF31 A)).symm_apply_apply
  inv_hom_id := LinearMap.ext
    ((Source.presentation A e).isoCok (frozenPrintedPrimitiveMF31 A)).apply_symm_apply

def canonicalSigmaPrintedPartImageIso31 (nz : A.potential ≠ 0) :
    (canonicalSigmaPrintedFunctor31 e nz).obj (⟨Lₚ⟩ : Cₘ) ≅
      (qϟ).obj ⟨rawFrozenPrintedPartCoh31 e⟩ :=
  (qϟ).mapIso ((canonicalSigmaPrintedPartCokerCoordinates31 e).symm)

theorem canonicalSigmaPrintedPartImageIso_inv31 (nz : A.potential ≠ 0) :
    (canonicalSigmaPrintedPartImageIso31 e nz).inv =
      (qϟ).map (canonicalSigmaPrintedPartCokerCoordinates31 e).hom := rfl

#print axioms canonicalSigmaPrintedPartCokerCoordinates31
#print axioms canonicalSigmaPrintedPartImageIso31
#print axioms canonicalSigmaPrintedPartImageIso_inv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
