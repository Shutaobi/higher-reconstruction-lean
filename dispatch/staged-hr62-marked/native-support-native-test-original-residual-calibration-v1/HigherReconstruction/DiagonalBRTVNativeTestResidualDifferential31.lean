import HigherReconstruction.DiagonalBRTVNativeTestResidualData31
import HigherReconstruction.DiagonalBRTVNativeTestConeRightRawZeroD31
import HigherReconstruction.DiagonalBRTVNativeTestConeRightRawAssoc31
import HigherReconstruction.DiagonalBRTVNativeTestConePreChain31

/-! The actual residual branches obey the exact original two-term
cone differential; in particular the low branch differentiates
to the upper branch precomposed by the printed f. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {X Y Z : S} (c : L.Test X Y Z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTestResidualY_d31 (x : NativeTestIdConeLift31 c) :
    (mappingCone (Table.post Y c.f)).d 0 (actualNativeTestResidualY31 c x) = 0 := by
  unfold actualNativeTestResidualY31
  have hi : (L.hom Y Z).d 0 c.i.val = 0 := c.i.property
  rw [map_sub,actualNativeTestConeYGen_d31,actualNativeTestConeRightRaw_zeroD31,
    hi,actualNativeTestConeRightRaw_zero31,sub_zero]

theorem actualNativeTestResidualX_d31 (x : NativeTestIdConeLift31 c) :
    (mappingCone (Table.post X c.f)).d (-1) (actualNativeTestResidualX31 c x) =
      (actualNativeTestConePreChain31 c c.f).app 0 (actualNativeTestResidualY31 c x) := by
  unfold actualNativeTestResidualX31 actualNativeTestResidualY31
  rw [map_sub,map_sub,actualNativeTestConeXGen_d31,actualNativeTestConeRightRaw_zeroD31,c.dh,
    actualNativeTestConePre_read31,actualNativeTestConePre_read31]
  exact congrArg (fun w : (mappingCone (Table.post X c.f)).X 0 =>
      actualNativeTestConeRightRaw31 c (zero_add 0) (actualNativeTestConeYGen31 c) c.f.val-w)
    (actualNativeTestConeRightRaw_assoc31 c (zero_add 0) (add_zero 0) (zero_add 0) (zero_add 0)
      x.x.val c.i.val c.f.val).symm

#print axioms actualNativeTestResidualY_d31
#print axioms actualNativeTestResidualX_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
