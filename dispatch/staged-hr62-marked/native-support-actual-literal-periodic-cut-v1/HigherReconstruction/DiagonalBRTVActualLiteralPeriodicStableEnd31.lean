import HigherReconstruction.DiagonalBRTVOriginalPeriodicGradeCompare31
import HigherReconstruction.DiagonalBRTVLiteralEntryCokerStableEndLinear31
import HigherReconstruction.DiagonalBRTVLiteralEntryCokerRep31

/-! Actual original-periodic H⁰ End is the stable End of its own
literal Coker representatives and actual finite free covers. This
uses the same original grade comparison; the given Dist is not
part of this End identification and is not supplied by it. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 5250
set_option synthInstance.maxHeartbeats 160000
private abbrev literalPeriodicSupportTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalPeriodicSupportTable31 k F

def actualLiteralPeriodicSupportStableEnd31
    (dist : actualTableRawSumDistType31 (actualTableHOnly31 (ℒ))) :
    letI := actualTableRawSumCatEnriched31 (actualTableHOnly31 (ℒ)) dist
    (s.actualLiteralEntryCokerRep31).StableEnd (actualTableRawSumCat31 (actualTableHOnly31 (ℒ)) dist) :=
  letI := actualTableRawSumCatEnriched31 (actualTableHOnly31 (ℒ)) dist
  fun Q => (actualTablePeriodicHGradeEquiv31 (ℒ) dist Q Q 0).symm.trans
    (s.actualLiteralCokerEndCoverLinearEquiv31 (Q:=Q) a.nonzerodivisor)

#print axioms actualLiteralPeriodicSupportStableEnd31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
