import HigherReconstruction.DiagonalBRTVBoundedNativeCone31

/-! Congruence of the literal bounded cone is stated with fixed source
and target before either closed representative is instantiated. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]

theorem nativeClosedCone_eq_of_subtype_eq31 {X Y : BoundedCoh R}
    (x y : {g : Homogeneous X Y 0 // delta 0 g = 0}) (h : x = y) :
    NativeCone31.cone x.val x.property = NativeCone31.cone y.val y.property := by
  cases h
  rfl

#print axioms nativeClosedCone_eq_of_subtype_eq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
