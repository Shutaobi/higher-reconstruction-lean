import HigherReconstruction.DiagonalBRTVActualFoldedPointOriginEntries31
import HigherReconstruction.DiagonalBRTVActualFoldedPointVacuum31
import HigherReconstruction.DiagonalBRTVLiteralEndUnitAtOrigin31

/-! The actual folded representative of the printed closed point has
a non-boundary identity. No change of factorization or choice of
other model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I} {b : I → P k I}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private abbrev literalFoldedPointTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg

theorem actualFoldedPointHZeroIdentity_ne_zero31
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b) :
    (literalFoldedPointTable31 F).ident (ULift.up (Z2.fold (point hb))) ≠ 0 :=
  literalEndIdentity_ne_zero_of_minimal_entries31
    (ULift.up (Z2.fold (point hb))) (actualFoldedPointVacuumIdx31 hb)
    (actualFoldedPoint_entry_originZero31 h hb)

#print axioms actualFoldedPointHZeroIdentity_ne_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
