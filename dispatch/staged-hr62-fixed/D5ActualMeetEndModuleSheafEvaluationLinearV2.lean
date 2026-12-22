import D5ActualMeetEndModuleSheaf
import D5ActualMeetInsideEndReadRingHom
import D5ActualMeetEndOpenModule

/-! The actual End sheaf evaluation is linear for the intrinsic
ring Γ(W,O_X), not merely for the old top or Cartan scalar. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

private theorem nativeActualMeetEval_openRestriction_self (W : X.Opens) (a : chartRing W) :
    nativeActualOpenRingRestriction W W le_rfl a = a := by
  have h : homOfLE (le_rfl : W ≤ W) = 𝟙 W := Subsingleton.elim _ _
  change (X.presheaf.map (homOfLE (le_rfl : W ≤ W)).op).hom a = a
  rw [h]
  exact congrArg (fun g : X.presheaf.obj (op W) ⟶ X.presheaf.obj (op W) => g.hom a)
    (X.presheaf.map_id (op W))

def nativeActualMeetEndModuleSheafEvaluationLinear (W : X.Opens) (T : X.Modules) :
    (chartSections W (nativeActualMeetEndModuleSheaf T) : Type u) →ₗ[X.presheaf.obj (op W)]
      NativeActualEndOnOpen T W where
  toFun f := nativeActualMeetInsideEndRead W W le_rfl T f
  map_add' f g := map_add (nativeActualMeetInsideEndReadRingHom W W le_rfl T) f g
  map_smul' a f := by
    let r := nativeActualMeetInsideEndReadRingHom W W le_rfl T
    let F : End (nativeActualMeetCoefficientSheaf W T) := f
    have h : r (nativeActualMeetEndOpenScalar W T a) = nativeActualMeetEndOnOpenScalar W T a := by
      change nativeActualMeetInsideEndRead W W le_rfl T (nativeActualMeetEndOpenScalar W T a) = _
      rw [nativeActualMeetEndOpenScalar_insideRead, nativeActualMeetEval_openRestriction_self W a]
    change r (nativeActualMeetEndOpenScalar W T a * F) = a • r F
    rw [map_mul, h]
    apply LinearMap.ext
    intro x
    rfl

theorem nativeActualMeetEndModuleSheafEvaluationLinear_apply (W : X.Opens) (T : X.Modules)
    (f : chartSections W (nativeActualMeetEndModuleSheaf T)) :
    nativeActualMeetEndModuleSheafEvaluationLinear W T f =
      nativeActualMeetInsideEndRead W W le_rfl T f := rfl

#print axioms nativeActualMeetEndModuleSheafEvaluationLinear
#print axioms nativeActualMeetEndModuleSheafEvaluationLinear_apply
end HigherReconstruction.D5ActualAffine
end
