import D5ActualMeetInsideEndReadRingHom
import D5ActualMeetEndGenuineRestrictFace
import D5ActualMeetEndInsideSeparated

/-! The genuine same-module End restriction preserves multiplication.
The proof uses all the actual inside reads, not a replacement
by top sections on nonaffine opens. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualMeetEndRestrict_mul (W V : X.Opens) (h : V ≤ W) (T : X.Modules)
    (f g : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualMeetEndRestrict W V h T (f * g) =
      nativeActualMeetEndRestrict W V h T f * nativeActualMeetEndRestrict W V h T g := by
  apply nativeActualMeetEnd_eq_of_insideReads V T
  intro Z hz
  let r := nativeActualMeetEndRestrict W V h T
  let e := nativeActualMeetInsideEndReadRingHom W Z (hz.trans h) T
  let d := nativeActualMeetInsideEndReadRingHom V Z hz T
  have read (a : End (nativeActualMeetCoefficientSheaf W T)) : d (r a) = e a :=
    nativeActualMeetEndRestrict_insideRead W V Z h hz T a
  change d (r (f * g)) = d (r f * r g)
  calc
    _ = e (f * g) := read _
    _ = e f * e g := e.map_mul _ _
    _ = d (r f) * d (r g) := congrArg₂ (· * ·) (read f).symm (read g).symm
    _ = _ := (d.map_mul _ _).symm

#print axioms nativeActualMeetEndRestrict_mul
end HigherReconstruction.D5ActualAffine
end
