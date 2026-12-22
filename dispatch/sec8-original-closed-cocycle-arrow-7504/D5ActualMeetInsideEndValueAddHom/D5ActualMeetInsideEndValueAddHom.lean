import D5ActualMeetInsideEndReadRingHom

/-! Evaluation of a genuine meet end on one section below its
window is additive in the end. Use the verified same-T ring read. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}}

def nativeActualMeetInsideEndValueAddHom (W V : X.Opens) (h : V ≤ W) (T : X.Modules)
    (z : chartSections V T) : End (nativeActualMeetCoefficientSheaf W T) →+ chartSections V T where
  toFun := fun f => nativeActualMeetInsideEndReadRingHom W V h T f z
  map_zero' := by rw [map_zero, LinearMap.zero_apply]
  map_add' f g := by rw [map_add, LinearMap.add_apply]

theorem nativeActualMeetInsideEndValueAddHom_apply (W V : X.Opens) (h : V ≤ W) (T : X.Modules)
    (z : chartSections V T) (f : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualMeetInsideEndValueAddHom W V h T z f = nativeActualMeetInsideEndRead W V h T f z :=
  rfl

#print axioms nativeActualMeetInsideEndValueAddHom
#print axioms nativeActualMeetInsideEndValueAddHom_apply
end HigherReconstruction.D5ActualAffine
end
