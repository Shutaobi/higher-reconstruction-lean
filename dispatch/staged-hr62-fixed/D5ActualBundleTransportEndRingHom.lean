import D5ActualBundleTransportFaithful

/-! The literal original endomorphism of the chosen U embeds
as its transported endomorphism, preserving the multiplication
order and the marked idempotent. No replacement End algebra. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

def nativeActualTransportEndHom (ε : X ≅ Y) (U : Y.Modules) :
    End U →+* End ((nativeActualBundleTransportAlongIso ε).obj U) where
  toFun f := (nativeActualBundleTransportAlongIso ε).map f
  map_one' := (nativeActualBundleTransportAlongIso ε).map_id U
  map_mul' f g := (nativeActualBundleTransportAlongIso ε).map_comp g f
  map_zero' := by
    apply SheafOfModules.hom_ext
    ext V x
    rfl
  map_add' f g := by
    apply SheafOfModules.hom_ext
    ext V x
    rfl

theorem nativeActualTransportEndHom_injective (ε : X ≅ Y) (U : Y.Modules) :
    Function.Injective (nativeActualTransportEndHom ε U) :=
  nativeActualTransportMap_injective ε U U

#print axioms nativeActualTransportEndHom
#print axioms nativeActualTransportEndHom_injective
end HigherReconstruction.D5ActualAffine
end
