import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedInverseImage31
import HigherReconstruction.DiagonalBRTVHZeroIsoExactMatch31

/-! For the same canonical inverse Σ labels, retain the already fixed
two literal marks as actual closed inverse classes in the *same* MF
table. A later strict comparison may consume these closed witnesses
without changing the choice of the folded PV or the original i/p. -/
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

variable (nz : A.potential ≠ 0)
variable [(canonicalSigmaPrintedFunctor31 e nz).IsEquivalence]


def canonicalSigmaPrintedPointNativeMatch31 :
    (Tₘ).Match Lₖ ((canonicalSigmaPrintedEquivalence31 e nz).inverse.obj
      ((qϟ).obj ⟨Coh.residue R⟩)).val :=
  Table.originalHZeroIsoExactMatch31 (Tₘ) (canonicalSigmaPrintedPointInverseImageIso31 e nz)

def canonicalSigmaPrintedPartNativeMatch31 :
    (Tₘ).Match Lₚ ((canonicalSigmaPrintedEquivalence31 e nz).inverse.obj
      ((qϟ).obj ⟨rawFrozenPrintedPartCoh31 e⟩)).val :=
  Table.originalHZeroIsoExactMatch31 (Tₘ) (canonicalSigmaPrintedPartInverseImageIso31 e nz)

theorem canonicalSigmaPrintedPointNativeMatch_f31 :
    Table.degreeZero (canonicalSigmaPrintedPointNativeMatch31 e nz).f =
      (canonicalSigmaPrintedPointInverseImageIso31 e nz).hom :=
  Table.originalHZeroIsoExactMatch_f31 (Tₘ) (canonicalSigmaPrintedPointInverseImageIso31 e nz)

omit [IsLocalRing R] in
theorem canonicalSigmaPrintedPartNativeMatch_f31 :
    Table.degreeZero (canonicalSigmaPrintedPartNativeMatch31 e nz).f =
      (canonicalSigmaPrintedPartInverseImageIso31 e nz).hom :=
  Table.originalHZeroIsoExactMatch_f31 (Tₘ) (canonicalSigmaPrintedPartInverseImageIso31 e nz)

#print axioms canonicalSigmaPrintedPointNativeMatch31
#print axioms canonicalSigmaPrintedPartNativeMatch31
#print axioms canonicalSigmaPrintedPointNativeMatch_f31
#print axioms canonicalSigmaPrintedPartNativeMatch_f31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
