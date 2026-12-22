import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedAlphaIncCokerCollapse31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedResidueProjector31

/-! The actual original α∘i matches the literal Σ composition.
The final rewrap changes just the label wrapper, not the H⁰ map. -/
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



omit [CharZero k] [IsLocalRing R] in
theorem canonicalSigmaPrintedProjection_map_rewrap31 {X Y : OriginalCohCat31 R}
    (f : X ⟶ Y) :
    (canonicalSigmaPrintedProjection31 k R).map f = (canonicalPrintedRefQ31 k R).map f :=
  rfl

theorem canonicalSigmaPrintedAlphaInc31 (nz : A.potential ≠ 0) :
    canonicalSigmaPrintedAlphaIncComposite31 e nz = canonicalPrintedP0IntoResidue31 e nz := by
  have hread := canonicalSigmaPrintedAlphaIncComposite_coker31 e nz
  have hcollapse := canonicalSigmaPrintedAlphaIncMapCollapse31 e
  have hrelabel := canonicalSigmaPrintedProjection_map_rewrap31 (k:=k)
    (canonicalSigmaPrintedSelectedAlphaArrow31 e)
  have horiginal : (canonicalPrintedRefQ31 k R).map (canonicalSigmaPrintedSelectedAlphaArrow31 e) =
      canonicalPrintedP0IntoResidue31 e nz :=
    (canonicalPrintedP0IntoResidue_read31 e nz).symm
  exact (hread.trans hcollapse).trans (hrelabel.trans horiginal)

#print axioms canonicalSigmaPrintedProjection_map_rewrap31
#print axioms canonicalSigmaPrintedAlphaInc31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
