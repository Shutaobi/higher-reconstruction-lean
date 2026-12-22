import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31
import HigherReconstruction.DiagonalBRTVFrozenPrintedP0FoldEntry31

/-! Typed scopes for the exact literal `Z2` labels and the canonical SY
target; these abbreviations do not change either model. -/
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

abbrev canonicalSigmaPrintedReference31 (k R : Type u) [Field k] [CommRing R] [Algebra k R] :=
  actualSYReferenceSingularity31 k (R:=R)

abbrev canonicalSigmaPrintedPartEntry31 : Coh R :=
  (Source.presentation A e).entryCok (frozenPrintedPartLabel31 A).down

abbrev canonicalSigmaPrintedWholeEntry31 : Coh R :=
  (Source.presentation A e).entryCok (frozenPrintedWholeLabel31 A).down

abbrev canonicalSigmaPrintedInputTable31 (A : Split k I D) :
    Table.{u,u,u+1} k (Z2.Label A.normalized.potential) :=
  (Z2.literal (algebraMap k (P k I)) A.normalized.potential).dg

#print axioms canonicalSigmaPrintedReference31
#print axioms canonicalSigmaPrintedPartEntry31
#print axioms canonicalSigmaPrintedWholeEntry31
#print axioms canonicalSigmaPrintedInputTable31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
