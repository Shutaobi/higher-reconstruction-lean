import D5ActualBundleTransportAlongIso

/-! True scheme-iso transport sends zero to zero on the very same
sections, for arbitrary endpoints of an ordinary module arrow. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualBundleTransportAlongIso_map_zero (ε : X ≅ Y) (M N : Y.Modules) :
    (nativeActualBundleTransportAlongIso ε).map (0 : M ⟶ N) = 0 := by
  apply SheafOfModules.hom_ext
  ext V z : 2
  rfl

#print axioms nativeActualBundleTransportAlongIso_map_zero
end HigherReconstruction.D5ActualAffine
end
