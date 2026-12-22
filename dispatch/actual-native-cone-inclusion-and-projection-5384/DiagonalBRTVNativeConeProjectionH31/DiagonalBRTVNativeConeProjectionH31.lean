import HigherReconstruction.DiagonalBRTVNativeConeSecondCohom31

/-! The original cone second coordinate induces the actual connecting
map on every homogeneous cohomology group. Its readback is the
native degree-(n+1) source class, independent of cycle representatives. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTriangle DiagonalTower
open DiagonalClasses (cycles cls cls_pick pick)
universe u v
variable {k : Type u} [Field k] {D E : Cochain.{u,v} k} (f : Chain D E)

def actualNativeConeProjectionH31 (n : ℤ) (x : DiagonalClasses.H (mappingCone f) n) :
    DiagonalClasses.H D (n+1) :=
  cls D (n+1) (actualNativeConeSecondCycle31 f (pick (mappingCone f) n x))

theorem actualNativeConeProjectionH_cls31 (n : ℤ) (x : cycles (mappingCone f) n) :
    actualNativeConeProjectionH31 f n (cls (mappingCone f) n x) =
      cls D (n+1) (actualNativeConeSecondCycle31 f x) :=
  actualNativeConeSecondCycle_clsCongr31 f n _ _ (cls_pick (cls (mappingCone f) n x))

#print axioms actualNativeConeProjectionH31
#print axioms actualNativeConeProjectionH_cls31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
