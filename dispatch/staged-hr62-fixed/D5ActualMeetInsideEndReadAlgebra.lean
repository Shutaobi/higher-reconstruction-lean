import D5ActualOriginalCechMeetEndFaceRead
import D5ActualGlobalEndAlgebraScalar

/-! Evaluation at V of a genuine end of C_W(T), conjugated by the
same-T inside section equivalence. The algebra on both sides uses
the same original top scalar map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} {B : Type u} [CommRing B]

def nativeActualMeetInsideEndReadAlg (a : B →+* chartRing (⊤ : X.Opens))
    (W V : X.Opens) (h : V ≤ W) (T : X.Modules) :
    letI : Algebra B (End (nativeActualMeetCoefficientSheaf W T)) :=
      nativeActualGlobalEndBaseAlgebra a (nativeActualMeetCoefficientSheaf W T)
    letI : Algebra B (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseAlgebra a V T
    End (nativeActualMeetCoefficientSheaf W T) →ₐ[B] NativeActualEndOnOpen T V := by
  let C := nativeActualMeetCoefficientSheaf W T
  letI : Algebra B (End C) := nativeActualGlobalEndBaseAlgebra a C
  letI : Algebra B (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseAlgebra a V T
  letI : Algebra B (NativeActualEndOnOpen C V) := nativeActualEndOnOpenBaseAlgebra a V C
  let E : End C →ₐ[B] NativeActualEndOnOpen C V := nativeActualGlobalEnd_evalAlg a V C
  let e := nativeActualMeetSectionsInsideEquiv W V h T
  refine
    { toFun := nativeActualMeetInsideEndRead W V h T
      map_zero' := ?_
      map_one' := ?_
      map_add' := ?_
      map_mul' := ?_
      commutes' := ?_ }
  · apply LinearMap.ext
    intro x
    change e.symm (E 0 (e x)) = 0
    rw [map_zero, LinearMap.zero_apply, map_zero]
  · apply LinearMap.ext
    intro x
    change e.symm (E 1 (e x)) = x
    rw [map_one]
    exact e.symm_apply_apply x
  · intro f g
    apply LinearMap.ext
    intro x
    change e.symm (E (f + g) (e x)) = e.symm (E f (e x)) + e.symm (E g (e x))
    rw [map_add, LinearMap.add_apply, map_add]
  · intro f g
    apply LinearMap.ext
    intro x
    change e.symm (E (f * g) (e x)) = e.symm (E f (e (e.symm (E g (e x)))))
    rw [map_mul]
    change e.symm (E f (E g (e x))) = e.symm (E f (e (e.symm (E g (e x)))))
    rw [e.apply_symm_apply]
  · intro b
    apply LinearMap.ext
    intro x
    let q : B →+* chartRing V := nativeActualOpenBaseScalar a V
    change e.symm (E (algebraMap B (End C) b) (e x)) =
      (algebraMap (chartRing V) (Module.End (chartRing V) (chartSections V T)) (q b)) x
    rw [E.commutes b]
    change e.symm ((algebraMap (chartRing V) (Module.End (chartRing V) (chartSections V C)) (q b)) (e x)) = _
    simp only [Module.algebraMap_end_apply, map_smul, e.symm_apply_apply]

theorem nativeActualMeetInsideEndReadAlg_apply (a : B →+* chartRing (⊤ : X.Opens))
    (W V : X.Opens) (h : V ≤ W) (T : X.Modules)
    (f : End (nativeActualMeetCoefficientSheaf W T)) :
    letI : Algebra B (End (nativeActualMeetCoefficientSheaf W T)) :=
      nativeActualGlobalEndBaseAlgebra a (nativeActualMeetCoefficientSheaf W T)
    letI : Algebra B (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseAlgebra a V T
    nativeActualMeetInsideEndReadAlg a W V h T f = nativeActualMeetInsideEndRead W V h T f :=
  rfl

#print axioms nativeActualMeetInsideEndReadAlg
#print axioms nativeActualMeetInsideEndReadAlg_apply
end HigherReconstruction.D5ActualAffine
end
