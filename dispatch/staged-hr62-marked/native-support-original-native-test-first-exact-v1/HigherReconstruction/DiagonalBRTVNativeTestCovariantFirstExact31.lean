import HigherReconstruction.DiagonalBRTVNativeConeIncludeExact31

/-! First genuine covariant exactness for the original native Test.
Take the original cone inclusion, then the actual representing
check. Quasi injectivity identifies the same kernel, preserving the
chosen arrows f and i at every actual homogeneous degree. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower
open DiagonalClasses (cycles cls exacts onH onH_cls onH_bij)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S} {X Y Z : S}
variable (c : L.Test X Y Z)

theorem actualNativeTestConeInclude_check31 (W : S) (n : ℤ) (y : (L.hom W Y).X n) :
    (c.check W).app n ((actualNativeConeInclude31 (Table.post W c.f)).app n y) =
      (Table.post W c.i).app n y := by
  change L.m (zero_add n) c.i.val y + L.m (show -1+(n+1)=n by omega) c.h 0 =
    L.m (zero_add n) c.i.val y
  rw [map_zero,add_zero]

theorem actualNativeTestConeInclude_checkH31 (W : S) (n : ℤ) (y : L.Hom W Y n) :
    onH (c.check W) n (onH (actualNativeConeInclude31 (Table.post W c.f)) n y) =
      onH (Table.post W c.i) n y := by
  obtain ⟨a,rfl⟩ := (exacts (L.hom W Y) n).mkQ_surjective y
  change onH (c.check W) n (onH (actualNativeConeInclude31 (Table.post W c.f)) n
     (cls (L.hom W Y) n a)) = onH (Table.post W c.i) n (cls (L.hom W Y) n a)
  rw [onH_cls,onH_cls,onH_cls]
  exact congrArg (cls (L.hom W Z) n) (Subtype.ext (actualNativeTestConeInclude_check31 c W n a.val))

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

#print axioms actualNativeTestConeInclude_check31
#print axioms actualNativeTestConeInclude_checkH31
#print axioms actualNativeTest_covariantFirstExact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
