import HigherReconstruction.DiagonalBRTVNativeTestPrecomposeLift31
import HigherReconstruction.DiagonalBRTVNativeConeProjectionH31

/-! The actual cone projection of a lift of any original closed arrow
is multiplication by the actual single class obtained from the
identity lift. The same original Test and the same degree-one class
are used; no arbitrary covariant connecting map is postulated. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
open DiagonalClasses (cls onH onH_bij)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {X Y Z W : S} (c : L.Test X Y Z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTestProjection_matchesComp31 (hc : c.represents)
    {q : ℤ} (z : L.ZMap W Z q)
    (a : DiagonalClasses.H (mappingCone (Table.post W c.f)) (0+q))
    (ha : onH (c.check W) (0+q) a = cls (L.hom W Z) (0+q) (actualNativeTestLeftIdCycle31 z)) :
    actualNativeConeProjectionH31 (Table.post W c.f) (0+q) a =
      L.comp (show (0+1)+q=(0+q)+1 by omega)
        (actualNativeTestConnectingClass31 c hc) (cls (L.hom W Z) q z) := by
  let x := actualNativeTest_chooseIdConeLift31 c hc
  have he : a = cls (mappingCone (Table.post W c.f)) (0+q)
      (actualNativeTestConePrecomposeCycle31 c x.x z) :=
    (onH_bij (c.check W) (hc W) (0+q)).injective
      (ha.trans (actualNativeTestPrecomposeLift_read31 c x z).symm)
  rw [he,actualNativeConeProjectionH_cls31,
    actualNativeTestConnectingClass_anyLift31 c hc x,Table.comp_cls]
  exact congrArg (cls (L.hom W X) ((0+q)+1)) (Subtype.ext rfl)

#print axioms actualNativeTestProjection_matchesComp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
