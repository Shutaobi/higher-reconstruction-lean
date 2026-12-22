import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedIncInverseImageSquare31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedProjectorInverseImageSquare31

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
  let a := canonicalPrintedP0IntoResidue31 e nz
  let b := canonicalPrintedResidueToP031 e nz
  let j := E.inverse.map a
  let r := E.inverse.map b
  have hret : j ≫ r = 𝟙 _ := by
    change E.inverse.map a ≫ E.inverse.map b = _
    rw [← E.inverse.map_comp, canonicalPrintedP0_retractionOnResidue31 e nz, E.inverse.map_id]
  have hi : i ≫ β.hom = α.hom ≫ j := canonicalSigmaPrintedIncInverseImageSquare31 e nz
  have he : p ≫ i = canonicalSigmaPrintedProjectorClass31 A :=
    (Tₘ).comp_cls (zero_add (0:ℤ)) (frozenPrintedEntryInc31 A) (frozenPrintedEntryRet31 A)
  have hz : (p ≫ i) ≫ β.hom = β.hom ≫ E.inverse.map (b ≫ a) := by
    rw [he]
    exact canonicalSigmaPrintedProjectorInverseImageSquare31 e nz
  have h : (p ≫ α.hom) ≫ j = (β.hom ≫ r) ≫ j := calc
    _ = p ≫ (α.hom ≫ j) := Category.assoc _ _ _
    _ = p ≫ (i ≫ β.hom) := congrArg (fun x => p ≫ x) hi.symm
    _ = (p ≫ i) ≫ β.hom := (Category.assoc _ _ _).symm
    _ = β.hom ≫ E.inverse.map (b ≫ a) := hz
    _ = _ := by rw [E.inverse.map_comp, Category.assoc]
  change p ≫ α.hom = β.hom ≫ r
  calc
    _ = ((p ≫ α.hom) ≫ j) ≫ r := by rw [Category.assoc, hret, Category.comp_id]
    _ = ((β.hom ≫ r) ≫ j) ≫ r := congrArg (fun x => x ≫ r) h
    _ = _ := by rw [Category.assoc, hret, Category.comp_id]

#print axioms canonicalSigmaPrintedRetInverseImageSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
