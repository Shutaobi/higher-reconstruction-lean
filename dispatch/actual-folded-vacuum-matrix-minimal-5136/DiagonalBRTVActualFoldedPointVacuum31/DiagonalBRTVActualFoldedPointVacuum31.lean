import HigherReconstruction.DiagonalBRTVObjects
import HigherReconstruction.DiagonalTargetPoint

/-! A literal diagonal index of the same selected actual factorization:
the all-left, exterior degree-zero vacuum in the existing basis. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I} {b : I → P k I}
set_option maxRecDepth 4400

def literalExteriorVacuumIdx31 : (n : ℕ) → ExteriorFiniteBasis.Idx n
  | 0 => PUnit.unit
  | n + 1 => Sum.inl (literalExteriorVacuumIdx31 n)

def actualFoldedPointVacuumIdx31 (hb : Splits F b) : (Z2.fold (point hb)).size.idx :=
  literalExteriorVacuumIdx31 (Fintype.card I)

#print axioms actualFoldedPointVacuumIdx31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
