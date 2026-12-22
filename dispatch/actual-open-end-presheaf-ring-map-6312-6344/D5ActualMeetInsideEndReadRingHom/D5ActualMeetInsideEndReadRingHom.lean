import D5ActualMeetInsideEndReadAlgebra

/-! Forget only the top scalar of the checked algebra read. The ring map
still evaluates the very same genuine meet end, on the original T. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualMeetInsideEndReadRingHom (W V : X.Opens) (h : V ≤ W) (T : X.Modules) :
    End (nativeActualMeetCoefficientSheaf W T) →+* NativeActualEndOnOpen T V := by
  let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let a : R →+* chartRing (⊤ : X.Opens) := RingHom.id R
  letI : Algebra R (End (nativeActualMeetCoefficientSheaf W T)) :=
    nativeActualGlobalEndBaseAlgebra a (nativeActualMeetCoefficientSheaf W T)
  letI : Algebra R (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseAlgebra a V T
  exact (nativeActualMeetInsideEndReadAlg a W V h T).toRingHom

theorem nativeActualMeetInsideEndReadRingHom_apply (W V : X.Opens) (h : V ≤ W) (T : X.Modules)
    (f : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualMeetInsideEndReadRingHom W V h T f = nativeActualMeetInsideEndRead W V h T f :=
  rfl

#print axioms nativeActualMeetInsideEndReadRingHom
#print axioms nativeActualMeetInsideEndReadRingHom_apply
end HigherReconstruction.D5ActualAffine
end
