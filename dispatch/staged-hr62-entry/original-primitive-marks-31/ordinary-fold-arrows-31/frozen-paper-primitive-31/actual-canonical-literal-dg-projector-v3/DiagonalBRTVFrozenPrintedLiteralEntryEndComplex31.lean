import HigherReconstruction.DiagonalBRTVFrozenPrintedResidualModelToLiteralEnd31
import HigherReconstruction.DiagonalBRTVFrozenPrintedLiteralEntryEndMatchesResidual31
import Mathlib.Data.Complex.Basic

/-! The manuscript specializes the field to C. The original odd-branch
square-root choice is discharged by the actual imaginary unit. No
dg comparison is supplied by this choice. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries DiagonalDGA
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
universe v w
variable {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
variable {D : Type v} [Fintype D] {D' : Type w} [Fintype D']
variable (A : Split ℂ I D) (B : Split ℂ I' D')

theorem frozenPrintedResidualModelToLiteralEnd_complex31 :
    Zigzag (HExt.model A.normalized.reduced A.normalized.o.isSome)
      (frozenPrintedLiteralEntryEnd31 A) :=
  frozenPrintedResidualModelToLiteralEnd31 A (fun _ => ⟨Complex.I, Complex.I_mul_I⟩)

theorem frozenPrintedLiteralEntryEnd_matchesResidual_complex31
    (z : Zigzag (frozenPrintedLiteralEntryEnd31 A) (frozenPrintedLiteralEntryEnd31 B)) :
    HExt.Match A.normalized.cols A.normalized.y A.normalized.w A.normalized.o
      B.normalized.cols B.normalized.y B.normalized.w B.normalized.o :=
  frozenPrintedLiteralEntryEnd_matchesResidual31 A B (fun _ => ⟨Complex.I, Complex.I_mul_I⟩)
    (fun _ => ⟨Complex.I, Complex.I_mul_I⟩) z

#print axioms frozenPrintedResidualModelToLiteralEnd_complex31
#print axioms frozenPrintedLiteralEntryEnd_matchesResidual_complex31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
