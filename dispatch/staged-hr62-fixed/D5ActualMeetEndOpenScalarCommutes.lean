import D5ActualMeetEndOpenModule
import D5ActualMeetInsideEndReadRingHom
import D5ActualMeetEndInsideSeparated

/-! The actual O(W) scalar commutes with the true meet endomorphisms.
The coefficient is the original restriction on each inside open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualMeetEndOpenScalar_commutes (W : X.Opens) (T : X.Modules)
    (a : chartRing W) (f : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualMeetEndOpenScalar W T a * f = f * nativeActualMeetEndOpenScalar W T a := by
  apply nativeActualMeetEnd_eq_of_insideReads W T
  intro V h
  let E := nativeActualMeetInsideEndReadRingHom W V h T
  let s := nativeActualMeetEndOpenScalar W T a
  let b : chartRing V := nativeActualOpenRingRestriction W V h a
  have read : E s = nativeActualMeetEndOnOpenScalar V T b :=
    nativeActualMeetEndOpenScalar_insideRead W V h T a
  change E (s * f) = E (f * s)
  rw [E.map_mul s f, E.map_mul f s, read]
  apply LinearMap.ext
  intro x
  change b • E f x = E f (b • x)
  exact (map_smul (E f) b x).symm

#print axioms nativeActualMeetEndOpenScalar_commutes
end HigherReconstruction.D5ActualAffine
end
