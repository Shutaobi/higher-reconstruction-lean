import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutToCapBoundaryRows31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceBounded31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutProjectionComm31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatRowMapChain31

/-! The genuine raw chain map from the original uncut integer periodic
resolution to its own bounded Coker cap. The uncut source is not sent
to a bounded localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita BoundedCoh DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool)

def actualLiteralFreeSourceUncutToCappedChain31 (n : ℕ) :
    Chain (actualNativeNegativeNatCochain31 (actualLiteralFreeSourceRows31 s Q a initial))
      (actualLiteralFreeSourceCapped31 s Q a initial n).cochain :=
  let T := actualLiteralFreeSourceRows31 s Q a initial
  let C := actualLiteralFreeSourceCap31 s Q a initial n
  let b := actualLiteralFreeSourceCapIndexProjection31 s Q a initial n
  actualNativeNegativeNatRowMapChain31 T (actualNativeNegativeNatCutRows31 T n C)
    (actualNativeNegativeNatCutProjection31 T n C b)
    (actualNativeNegativeNatCutProjection_comm31 T n C b
      (actualLiteralFreeSourceCapIndexProjection_into31 s Q a initial n)
      (actualLiteralFreeSourceCapIndexProjection_next31 s Q a initial n))

#print axioms actualLiteralFreeSourceUncutToCappedChain31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
