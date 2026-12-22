import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedIncInverseImageSquare31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedProjectorInverseImageSquare31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaRetractionMarkedSquare31

/-! Retraction for the same printed marker under the actual Σ inverse.
The already fixed inclusion and E11 projector force its image; a
different splitting is not selected. -/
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


theorem canonicalSigmaPrintedRetInverseImageSquare31 :
    canonicalSigmaPrintedRetClass31 A ≫ (canonicalSigmaPrintedPartInverseImageIso31 e nz).hom =
      (canonicalSigmaPrintedPointInverseImageIso31 e nz).hom ≫
        (canonicalSigmaPrintedEquivalence31 e nz).inverse.map (canonicalPrintedResidueToP031 e nz) := by
  let E := canonicalSigmaPrintedEquivalence31 e nz
  let α := canonicalSigmaPrintedPartInverseImageIso31 e nz
  let β := canonicalSigmaPrintedPointInverseImageIso31 e nz
  let i := canonicalSigmaPrintedIncClass31 A
  let p := canonicalSigmaPrintedRetClass31 A
  let Pₘ : Cϟ := (qϟ).obj ⟨rawFrozenPrintedPartCoh31 e⟩
  let Kₘ : Cϟ := (qϟ).obj ⟨Coh.residue R⟩
  let a : Pₘ ⟶ Kₘ := canonicalPrintedP0IntoResidue31 e nz
  let b : Kₘ ⟶ Pₘ := canonicalPrintedResidueToP031 e nz
  let j := E.inverse.map a
  let r := E.inverse.map b
  have hab : a ≫ b = 𝟙 Pₘ := canonicalPrintedP0_retractionOnResidue31 e nz
  have hret : j ≫ r = 𝟙 _ :=
    ((E.inverse.map_comp a b).symm.trans (congrArg (fun f => E.inverse.map f) hab)).trans
      (E.inverse.map_id Pₘ)
  have hi : i ≫ β.hom = α.hom ≫ j := canonicalSigmaPrintedIncInverseImageSquare31 e nz
  have he : p ≫ i = canonicalSigmaPrintedProjectorClass31 A :=
    (Tₘ).comp_cls (zero_add (0:ℤ)) (frozenPrintedEntryInc31 A) (frozenPrintedEntryRet31 A)
  have hz : canonicalSigmaPrintedProjectorClass31 A ≫ β.hom = β.hom ≫ E.inverse.map (b ≫ a) :=
    canonicalSigmaPrintedProjectorInverseImageSquare31 e nz
  have he' : (p ≫ i) ≫ β.hom = β.hom ≫ (r ≫ j) :=
    (congrArg (fun f => f ≫ β.hom) he).trans
      (hz.trans (congrArg (fun f => β.hom ≫ f) (E.inverse.map_comp b a)))
  exact canonicalSigmaRetractionMarkedSquare31 α β i p j r hi he' hret

#print axioms canonicalSigmaPrintedRetInverseImageSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
