import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedAlphaIncComposite31
import HigherReconstruction.DiagonalBRTVFrozenPrintedP0EntryAlphaR31

/-! Collapse the three exact coherent arrows before projecting to H⁰,
so no normalization of the expanded singular Yoneda composition is
needed in the final comparison. -/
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



abbrev canonicalSigmaPrintedSelectedAlphaArrow31 :
    (⟨rawFrozenPrintedPartCoh31 e⟩ : OriginalCohCat31 R) ⟶ ⟨Coh.residue R⟩ :=
  ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb).comp
    (frozenPrintedP0IncR31 e)

theorem canonicalSigmaPrintedAlphaIncCoherentCollapse31 :
    (canonicalSigmaPrintedPartCokerCoordinates31 e).hom ≫
      (canonicalSigmaPrintedIncCokerArrow31 e ≫ canonicalSigmaPrintedPVEntryArrow31 e) =
    canonicalSigmaPrintedSelectedAlphaArrow31 e := by
  rw [← Category.assoc]
  exact frozenPrintedEntryAlphaIncR31 e

theorem canonicalSigmaPrintedAlphaIncMapCollapse31 :
    ((qϟ).map (canonicalSigmaPrintedPartCokerCoordinates31 e).hom ≫
      (qϟ).map (canonicalSigmaPrintedIncCokerArrow31 e)) ≫
        (qϟ).map (canonicalSigmaPrintedPVEntryArrow31 e) =
      (qϟ).map (canonicalSigmaPrintedSelectedAlphaArrow31 e) := by
  let Q := canonicalSigmaPrintedProjection31 k R
  let i := (canonicalSigmaPrintedPartCokerCoordinates31 e).hom
  let j := canonicalSigmaPrintedIncCokerArrow31 e
  let f := canonicalSigmaPrintedPVEntryArrow31 e
  change (Q.map i ≫ Q.map j) ≫ Q.map f = _
  rw [Category.assoc, ← Q.map_comp j f, ← Q.map_comp i (j ≫ f)]
  exact congrArg (fun z => Q.map z) (canonicalSigmaPrintedAlphaIncCoherentCollapse31 e)

#print axioms canonicalSigmaPrintedAlphaIncCoherentCollapse31
#print axioms canonicalSigmaPrintedAlphaIncMapCollapse31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
