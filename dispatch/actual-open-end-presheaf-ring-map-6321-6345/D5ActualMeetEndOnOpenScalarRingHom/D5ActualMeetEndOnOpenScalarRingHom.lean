import D5ActualMeetEndOpenScalar

/-! Package multiplication by actual structure sections on the
same local section module. This uses the checked scalar action. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualMeetEndOnOpenScalarRingHom (V : X.Opens) (T : X.Modules) :
    (X.presheaf.obj (op V)) →+* Module.End (chartRing V) (chartSections V T) where
  toFun := nativeActualMeetEndOnOpenScalar V T
  map_zero' := by
    apply LinearMap.ext
    intro x
    change (0 : X.presheaf.obj (op V)) • x = 0
    exact zero_smul _ x
  map_one' := by
    apply LinearMap.ext
    intro x
    change (1 : X.presheaf.obj (op V)) • x = x
    exact one_smul _ x
  map_add' a b := by
    apply LinearMap.ext
    intro x
    change (a + b) • x = a • x + b • x
    exact add_smul a b x
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    change (a * b) • x = a • (b • x)
    exact mul_smul a b x

theorem nativeActualMeetEndOnOpenScalarRingHom_apply (V : X.Opens) (T : X.Modules)
    (a : chartRing V) :
    nativeActualMeetEndOnOpenScalarRingHom V T a = nativeActualMeetEndOnOpenScalar V T a := rfl

#print axioms nativeActualMeetEndOnOpenScalarRingHom
#print axioms nativeActualMeetEndOnOpenScalarRingHom_apply
end HigherReconstruction.D5ActualAffine
end
