import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedProjectorOnResidue31
import HigherReconstruction.DiagonalBRTVConstructedProjectivePrintedInverseEnd21
import HigherReconstruction.DiagonalBRTVConstructedProjectivePrintedInverseMark21

/-! The existing printed E11 has exactly the old residue projector as
its forward image. Pull it back using the same constructed inverse,
and keep the selected q(α) component in the same endpoint statement.
This is a computation in the original degree-zero category only. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
open Fibre (ConstructedProjectiveQuartetInputs31)
open Fibre.ConstructedProjectiveQuartetInputs31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)

def oldPrintedLiteralE11Class21 (A : Split k I D) :
    (printedInverseFoldPoint21 A.normalized.chart.hb) ⟶
      (printedInverseFoldPoint21 A.normalized.chart.hb) :=
  Table.degreeZero ((canonicalSigmaPrintedInputTable31 A).zcomp (zero_add (0:ℤ))
    (frozenPrintedEntryInc31 A) (frozenPrintedEntryRet31 A))

def oldPrintedResidueProjectorAsTable21 (nz : A.potential ≠ 0) :=
  (originalTableHZeroAsTable31 (canonicalSigmaPrintedReference31 k R).model).map
    (canonicalPrintedResidueToP031 e nz ≫ canonicalPrintedP0IntoResidue31 e nz)

theorem oldPrintedResidueProjector_push21 (nz : A.potential ≠ 0) :
    oldPrintedResidueProjectorAsTable21 e nz =
      printedCanonicalPushEnd21 (s:=Source.presentation A e) (Source.regular_fibre A nz)
        A.normalized.chart.h A.normalized.chart.hb (A.preserves_nonzero nz)
        (oldPrintedLiteralE11Class21 A) :=
  congrArg (fun x => (originalTableHZeroAsTable31
    (canonicalSigmaPrintedReference31 k R).model).map x)
    (canonicalSigmaPrintedProjectorOnResidue31 e nz)

def oldPrintedResidueProjector_pull21 (nz : A.potential ≠ 0)
    (p : ConstructedProjectiveQuartetInputs31 (Source.presentation A e)) :=
  let a := Source.regular_fibre A nz
  let h := A.normalized.chart.h
  let hb := A.normalized.chart.hb
  let hF := A.preserves_nonzero nz
  (congrArg (printedCanonicalPullEnd21 a h hb p hF)
    (oldPrintedResidueProjector_push21 e nz)).trans
      (printedCanonicalPullPushEnd21 a h hb p hF (oldPrintedLiteralE11Class21 A))

def oldPrintedSelectedProjectorAndAlpha21 (nz : A.potential ≠ 0)
    (p : ConstructedProjectiveQuartetInputs31 (Source.presentation A e)) :=
  And.intro (oldPrintedResidueProjector_pull21 e nz p)
    (printedInverseFoldResidue_arrow21 (Source.regular_fibre A nz)
      A.normalized.chart.h A.normalized.chart.hb p (A.preserves_nonzero nz))

#print axioms oldPrintedLiteralE11Class21
#print axioms oldPrintedResidueProjector_push21
#print axioms oldPrintedResidueProjector_pull21
#print axioms oldPrintedSelectedProjectorAndAlpha21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
