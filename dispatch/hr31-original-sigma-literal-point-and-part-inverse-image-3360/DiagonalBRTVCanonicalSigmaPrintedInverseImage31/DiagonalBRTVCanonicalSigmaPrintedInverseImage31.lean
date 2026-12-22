import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedPointImage31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedPartImage31

/-! Conditional only on equivalence of the actual Σ (not an arbitrary
old projection or dg Route), send the two selected object identifications
back to the original literal MF category using its actual inverse H⁰ functor. -/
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

abbrev canonicalSigmaPrintedEquivalence31 : Cₘ ≌ Cϟ :=
  (canonicalSigmaPrintedFunctor31 e nz).asEquivalence

def canonicalSigmaPrintedPointInverseImageIso31 :
    (⟨Lₖ⟩ : Cₘ) ≅
      (canonicalSigmaPrintedEquivalence31 e nz).inverse.obj ((qϟ).obj ⟨Coh.residue R⟩) :=
  ((canonicalSigmaPrintedEquivalence31 e nz).unitIso.app ⟨Lₖ⟩).trans
    ((canonicalSigmaPrintedEquivalence31 e nz).inverse.mapIso (canonicalSigmaPrintedPointImageIso31 e nz))

def canonicalSigmaPrintedPartInverseImageIso31 :
    (⟨Lₚ⟩ : Cₘ) ≅ (canonicalSigmaPrintedEquivalence31 e nz).inverse.obj
      ((qϟ).obj ⟨rawFrozenPrintedPartCoh31 e⟩) :=
  ((canonicalSigmaPrintedEquivalence31 e nz).unitIso.app ⟨Lₚ⟩).trans
    ((canonicalSigmaPrintedEquivalence31 e nz).inverse.mapIso (canonicalSigmaPrintedPartImageIso31 e nz))

theorem canonicalSigmaPrintedPointInverseImageIso_hom31 :
    (canonicalSigmaPrintedPointInverseImageIso31 e nz).hom =
      ((canonicalSigmaPrintedEquivalence31 e nz).unitIso.hom.app ⟨Lₖ⟩) ≫
        (canonicalSigmaPrintedEquivalence31 e nz).inverse.map
          ((qϟ).map (canonicalSigmaPrintedPVEntryArrow31 e)) := by
  let E := canonicalSigmaPrintedEquivalence31 e nz
  change E.unitIso.hom.app (⟨Lₖ⟩ : Cₘ) ≫
      E.inverse.map (canonicalSigmaPrintedPointImageIso31 e nz).hom = _
  rw [canonicalSigmaPrintedPointImageIso_hom31]

#print axioms canonicalSigmaPrintedPointInverseImageIso31
#print axioms canonicalSigmaPrintedPartInverseImageIso31
#print axioms canonicalSigmaPrintedPointInverseImageIso_hom31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
