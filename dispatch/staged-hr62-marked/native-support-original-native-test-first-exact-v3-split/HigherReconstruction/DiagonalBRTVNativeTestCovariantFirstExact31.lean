import HigherReconstruction.DiagonalBRTVNativeConeIncludeExact31
import HigherReconstruction.DiagonalBRTVNativeTestConeIncludeNaturality31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower
open DiagonalClasses (cycles cls exacts onH onH_cls onH_bij)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S} {X Y Z : S}
variable (c : L.Test X Y Z)

theorem actualNativeTest_covariantFirstExact31 (hc : c.represents)
    (W : S) (n : ℤ) (y : L.Hom W Y n) :
    onH (Table.post W c.i) n y = 0 ↔
      ∃ x : L.Hom W X n, onH (Table.post W c.f) n x = y := by
  rw [← actualNativeTestConeInclude_checkH31 c W n y]
  constructor
  · intro h
    have hz : onH (actualNativeConeInclude31 (Table.post W c.f)) n y = 0 :=
      (onH_bij (c.check W) (hc W) n).injective (h.trans (map_zero _).symm)
    exact (actualNativeConeInclude_H_exact31 (Table.post W c.f) n y).mp hz
  · intro h
    rw [(actualNativeConeInclude_H_exact31 (Table.post W c.f) n y).mpr h,map_zero]

#print axioms actualNativeTest_covariantFirstExact31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
