import HigherReconstruction.DiagonalBRTVFrozenPrintedP0Coker31
import HigherReconstruction.DiagonalBRTVFoldEntryCokerNaturality31

/-! The actual BRTV entry matrix of each printed all-E₁₁ split arrow,
and its naturality under the already fixed Fold/entry cokernel isomorphisms.
No choice of a marked path is used in these two squares. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper
open Axis.MatrixBar.FirstJet
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

abbrev frozenPrintedPartLabel31 (A : Split k I D) : Z2.Label A.normalized.potential :=
  ULift.up (Z2.fold (frozenPrintedPrimitiveMF31 A))

abbrev frozenPrintedWholeLabel31 (A : Split k I D) : Z2.Label A.normalized.potential :=
  ULift.up (Z2.fold (point A.normalized.chart.hb))

def frozenPrintedEntryInc31 (A : Split k I D) :
    (ordinary A.normalized.potential).model.dg.ZMap
      (frozenPrintedPartLabel31 A) (frozenPrintedWholeLabel31 A) 0 :=
  let r := frozenPrintedPrimitiveSplit31 A
  Fibre.foldEntryClosed31 r.inn r.di

def frozenPrintedEntryRet31 (A : Split k I D) :
    (ordinary A.normalized.potential).model.dg.ZMap
      (frozenPrintedWholeLabel31 A) (frozenPrintedPartLabel31 A) 0 :=
  let r := frozenPrintedPrimitiveSplit31 A
  Fibre.foldEntryClosed31 r.out r.do'

omit [IsLocalRing R] in
theorem frozenPrintedEntryInc_natural31 :
    ((Source.presentation A e).isoCok (point A.normalized.chart.hb)).toLinearMap.comp (frozenPrintedP0IncR31 e) =
      ((Source.presentation A e).onLiteralClosedCoker31 (frozenPrintedEntryInc31 A)).comp
        ((Source.presentation A e).isoCok (frozenPrintedPrimitiveMF31 A)).toLinearMap :=
  let r := frozenPrintedPrimitiveSplit31 A
  (Source.presentation A e).foldEntryCoker_naturality31 r.inn r.di

omit [IsLocalRing R] in
theorem frozenPrintedEntryRet_natural31 :
    ((Source.presentation A e).isoCok (frozenPrintedPrimitiveMF31 A)).toLinearMap.comp (frozenPrintedP0RetR31 e) =
      ((Source.presentation A e).onLiteralClosedCoker31 (frozenPrintedEntryRet31 A)).comp
        ((Source.presentation A e).isoCok (point A.normalized.chart.hb)).toLinearMap :=
  let r := frozenPrintedPrimitiveSplit31 A
  (Source.presentation A e).foldEntryCoker_naturality31 r.out r.do'

#print axioms frozenPrintedEntryInc31
#print axioms frozenPrintedEntryRet31
#print axioms frozenPrintedEntryInc_natural31
#print axioms frozenPrintedEntryRet_natural31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
