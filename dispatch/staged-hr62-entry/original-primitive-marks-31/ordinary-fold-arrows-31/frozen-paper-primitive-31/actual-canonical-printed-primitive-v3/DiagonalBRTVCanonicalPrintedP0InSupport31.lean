import HigherReconstruction.DiagonalBRTVCanonicalPrintedResidueProjector31
import HigherReconstruction.DiagonalBRTVSingHull

/-! The *same* canonical printed p₀ object is in the induced dg
residue hull, by the already verified literal H⁰ split, with no
replacement probe, no generation hypothesis and no MF comparison. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 155000

private abbrev printedSupportModel31 (k : Type u) [Field k] (R : Type u)
    [CommRing R] [Algebra k R] := actualSYReferenceSingularity31 k (R:=R)

theorem canonicalPrintedP0GrSplitResidue31 (nz : A.potential ≠ 0) :
    (printedSupportModel31 k R).model.dg.GrSplit
      ((canonicalPrintedRefQ31 k R).obj ⟨rawFrozenPrintedPartCoh31 e⟩).obj
      (printedSupportModel31 k R).residue 0 :=
  ⟨canonicalPrintedP0IntoResidue31 e nz, canonicalPrintedResidueToP031 e nz,
    canonicalPrintedP0_retractionOnResidue31 e nz⟩

theorem canonicalPrintedP0Hull31 (nz : A.potential ≠ 0) :
    (printedSupportModel31 k R).model.dg.Hull (printedSupportModel31 k R).residue
      ((canonicalPrintedRefQ31 k R).obj ⟨rawFrozenPrintedPartCoh31 e⟩).obj :=
  .summand (canonicalPrintedP0GrSplitResidue31 e nz) .base

def canonicalPrintedP0InSupport31 (nz : A.potential ≠ 0) :
    (printedSupportModel31 k R).supported.Obj :=
  ⟨((canonicalPrintedRefQ31 k R).obj ⟨rawFrozenPrintedPartCoh31 e⟩).obj,
    canonicalPrintedP0Hull31 e nz⟩

theorem canonicalPrintedP0InSupport_val31 (nz : A.potential ≠ 0) :
    (canonicalPrintedP0InSupport31 e nz).val =
      ((canonicalPrintedRefQ31 k R).obj ⟨rawFrozenPrintedPartCoh31 e⟩).obj := rfl

#print axioms canonicalPrintedP0GrSplitResidue31
#print axioms canonicalPrintedP0Hull31
#print axioms canonicalPrintedP0InSupport31
#print axioms canonicalPrintedP0InSupport_val31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
