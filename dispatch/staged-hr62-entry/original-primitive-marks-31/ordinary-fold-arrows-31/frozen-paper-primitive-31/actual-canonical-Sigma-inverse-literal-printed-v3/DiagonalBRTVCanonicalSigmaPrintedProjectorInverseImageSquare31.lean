import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedInverseImage31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedFunctorMarks31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedProjectorOnResidue31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaAdjointMarkedSquare31

/-! The same original E11 is the transported actual residue projector.
Only the verified H⁰ mate square is claimed, not a strict dg lift of
the inverse projection. -/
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


theorem canonicalSigmaPrintedProjectorInverseImageSquare31 :
    canonicalSigmaPrintedProjectorClass31 A ≫ (canonicalSigmaPrintedPointInverseImageIso31 e nz).hom =
      (canonicalSigmaPrintedPointInverseImageIso31 e nz).hom ≫
        (canonicalSigmaPrintedEquivalence31 e nz).inverse.map
          (canonicalPrintedResidueToP031 e nz ≫ canonicalPrintedP0IntoResidue31 e nz) := by
  let E := canonicalSigmaPrintedEquivalence31 e nz
  let β := canonicalSigmaPrintedPointImageIso31 e nz
  let p := canonicalSigmaPrintedProjectorClass31 A
  let q := canonicalPrintedResidueToP031 e nz ≫ canonicalPrintedP0IntoResidue31 e nz
  have hp : E.functor.map p = canonicalSigmaPrintedProjector31 e nz :=
    canonicalSigmaPrintedFunctor_projector31 e nz
  have hq : β.inv ≫ (E.functor.map p ≫ β.hom) = q := by
    rw [hp]
    exact (canonicalSigmaPrintedProjectorOnResidue31 e nz).symm
  apply canonicalSigmaAdjointMarkedSquare31 E β β p q
  calc
    _ = (β.hom ≫ β.inv) ≫ (E.functor.map p ≫ β.hom) := by
      rw [β.hom_inv_id, Category.id_comp]
    _ = β.hom ≫ (β.inv ≫ (E.functor.map p ≫ β.hom)) := Category.assoc _ _ _
    _ = _ := congrArg (fun x => β.hom ≫ x) hq

#print axioms canonicalSigmaPrintedProjectorInverseImageSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
