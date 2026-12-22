import D5ActualMeetInsideEndReadAlgebra

/-! Evaluation at the restriction of one actual T section is additive
in the genuine meet endomorphism. The common algebra scalar is the
original structure sheaf on the top open with its identity map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}}

def nativeActualMeetEndValueAtRestrictedSection (V W : X.Opens) (h : W ≤ V) (T : X.Modules)
    (z : chartSections V T) : End (nativeActualMeetCoefficientSheaf W T) →+ chartSections W T := by
  let R := X.presheaf.obj (op (⊤ : X.Opens))
  let a : R →+* chartRing (⊤ : X.Opens) := RingHom.id R
  let C := nativeActualMeetCoefficientSheaf W T
  letI : Algebra R (End C) := nativeActualGlobalEndBaseAlgebra a C
  letI : Algebra R (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra a W T
  let E : End C →ₐ[R] NativeActualEndOnOpen T W := nativeActualMeetInsideEndReadAlg a W W le_rfl T
  let x := nativeActualSectionsRestriction V W h T z
  exact
    { toFun := fun f => E f x
      map_zero' := by rw [map_zero, LinearMap.zero_apply]
      map_add' := fun f g => by rw [map_add, LinearMap.add_apply] }

theorem nativeActualMeetEndValueAtRestrictedSection_apply (V W : X.Opens) (h : W ≤ V) (T : X.Modules)
    (z : chartSections V T) (f : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualMeetEndValueAtRestrictedSection V W h T z f =
      nativeActualMeetInsideEndRead W W le_rfl T f (nativeActualSectionsRestriction V W h T z) :=
  rfl

#print axioms nativeActualMeetEndValueAtRestrictedSection
#print axioms nativeActualMeetEndValueAtRestrictedSection_apply
end HigherReconstruction.D5ActualAffine
end
