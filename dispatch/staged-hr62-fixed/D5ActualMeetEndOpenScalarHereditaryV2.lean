import D5ActualMeetEndOpenScalar
import D5ActualMeetInsideEndReadAlgebra

/-! Heredity of genuine meet-end multiplication and the literal
local structure scalar. The restriction uses the same T throughout;
this is not an identification with the end of arbitrary open sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

private theorem nativeActualMeetInsideEndRead_mul (W V : X.Opens) (h : V ≤ W) (T : X.Modules)
    (f g : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualMeetInsideEndRead W V h T (f * g) =
      nativeActualMeetInsideEndRead W V h T f * nativeActualMeetInsideEndRead W V h T g := by
  let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let a : R →+* chartRing (⊤ : X.Opens) := RingHom.id R
  letI : Algebra R (End (nativeActualMeetCoefficientSheaf W T)) :=
    nativeActualGlobalEndBaseAlgebra a (nativeActualMeetCoefficientSheaf W T)
  letI : Algebra R (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseAlgebra a V T
  exact (nativeActualMeetInsideEndReadAlg a W V h T).map_mul f g

theorem nativeActualMeetEndRestrict_mul (W V : X.Opens) (h : V ≤ W) (T : X.Modules)
    (f g : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualMeetEndRestrict W V h T (f * g) =
      nativeActualMeetEndRestrict W V h T f * nativeActualMeetEndRestrict W V h T g := by
  apply nativeActualMeetEnd_eq_of_insideReads V T
  intro Z hZ
  let r := nativeActualMeetEndRestrict W V h T
  calc
    _ = nativeActualMeetInsideEndRead W Z (hZ.trans h) T (f * g) :=
      nativeActualMeetEndRestrict_insideRead W V Z h hZ T (f * g)
    _ = nativeActualMeetInsideEndRead W Z (hZ.trans h) T f *
        nativeActualMeetInsideEndRead W Z (hZ.trans h) T g :=
      nativeActualMeetInsideEndRead_mul W Z (hZ.trans h) T f g
    _ = nativeActualMeetInsideEndRead V Z hZ T (r f) *
        nativeActualMeetInsideEndRead V Z hZ T (r g) :=
      congrArg₂ (fun a b : NativeActualEndOnOpen T Z => a * b)
        (nativeActualMeetEndRestrict_insideRead W V Z h hZ T f).symm
        (nativeActualMeetEndRestrict_insideRead W V Z h hZ T g).symm
    _ = _ := (nativeActualMeetInsideEndRead_mul V Z hZ T (r f) (r g)).symm

theorem nativeActualMeetEndRestrict_openScalar_mul (W V : X.Opens) (h : V ≤ W)
    (T : X.Modules) (a : chartRing W) (f : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualMeetEndRestrict W V h T (nativeActualMeetEndOpenScalar W T a * f) =
      nativeActualMeetEndOpenScalar V T (nativeActualOpenRingRestriction W V h a) *
        nativeActualMeetEndRestrict W V h T f := by
  rw [nativeActualMeetEndRestrict_mul, nativeActualMeetEndOpenScalar_restrict]

#print axioms nativeActualMeetEndRestrict_mul
#print axioms nativeActualMeetEndRestrict_openScalar_mul
end HigherReconstruction.D5ActualAffine
end
