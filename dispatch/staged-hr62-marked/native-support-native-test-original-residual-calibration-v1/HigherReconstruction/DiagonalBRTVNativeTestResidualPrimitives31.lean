import HigherReconstruction.DiagonalBRTVNativeTestResidualDifferential31
import HigherReconstruction.DiagonalBRTVNativeTestResidualEvaluation31
import HigherReconstruction.DiagonalBRTVNativeTwoRowBoundaryDetect31

/-! The actual right-module homotopy equations on the original two
cone generators. No external contravariant exactness or arbitrary
geometric triangle is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {X Y Z : S} (c : L.Test X Y Z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTestResidual_primitives31 (hc : c.represents) (x : NativeTestIdConeLift31 c) :
    ∃ a : (mappingCone (Table.post Y c.f)).X (-1),
      (mappingCone (Table.post Y c.f)).d (-1) a = actualNativeTestResidualY31 c x ∧
      ∃ b : (mappingCone (Table.post X c.f)).X (-2),
        (mappingCone (Table.post X c.f)).d (-2) b +
          (actualNativeTestConePreChain31 c c.f).app (-1) a = actualNativeTestResidualX31 c x :=
  actualNativeTwoRowBoundaryDetect31 (actualNativeTestConePreChain31 c c.f) (Table.pre Z c.f)
    (c.check Y) (c.check X) (hc Y) (hc X) (actualNativeTestConePre_checkComm31 c c.f) (-2)
    (actualNativeTestResidualY31 c x) (actualNativeTestResidualX31 c x)
    (actualNativeTestResidualAuxY31 c x) (actualNativeTestResidualAuxX31 c x)
    (actualNativeTestResidualY_d31 c x) (actualNativeTestResidualX_d31 c x)
    (actualNativeTestResidualY_eval31 c x) (actualNativeTestResidualX_eval31 c x)

#print axioms actualNativeTestResidual_primitives31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
