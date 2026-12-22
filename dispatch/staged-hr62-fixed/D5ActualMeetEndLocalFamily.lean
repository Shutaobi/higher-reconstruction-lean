import D5ActualMeetEndGenuineRestrictFace

/-! The inside action of a genuine end of C_U(T), and the direct
overlap condition for two such actions. The overlap in the hypothesis
is exactly U ∩ V with the two genuine restrictions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualMeetEndToAtlasLocal (U : X.Opens) (T : X.Modules)
    (a : End (nativeActualMeetCoefficientSheaf U T)) : AtlasLocalEnd T U where
  on V h := nativeActualMeetInsideEndRead U V h T a
  natural W V h hw x := by
    simpa only [nativeActualSectionsRestriction_apply] using
      nativeActualMeetInsideEndRead_natural U W V hw h T a x

theorem nativeActualMeetEndToAtlasLocal_agree (T : X.Modules) {U V : X.Opens}
    (a : End (nativeActualMeetCoefficientSheaf U T))
    (b : End (nativeActualMeetCoefficientSheaf V T))
    (h : nativeActualMeetEndRestrict U (U ⊓ V) inf_le_left T a =
      nativeActualMeetEndRestrict V (U ⊓ V) inf_le_right T b) :
    AtlasLocalEndsAgree (nativeActualMeetEndToAtlasLocal U T a)
      (nativeActualMeetEndToAtlasLocal V T b) := by
  intro Z hU hV
  let z : Z ≤ U ⊓ V := le_inf hU hV
  calc
    _ = nativeActualMeetInsideEndRead (U ⊓ V) Z z T
        (nativeActualMeetEndRestrict U (U ⊓ V) inf_le_left T a) :=
      (nativeActualMeetEndRestrict_insideRead U (U ⊓ V) Z inf_le_left z T a).symm
    _ = nativeActualMeetInsideEndRead (U ⊓ V) Z z T
        (nativeActualMeetEndRestrict V (U ⊓ V) inf_le_right T b) :=
      congrArg (fun f : End (nativeActualMeetCoefficientSheaf (U ⊓ V) T) =>
        nativeActualMeetInsideEndRead (U ⊓ V) Z z T f) h
    _ = _ := nativeActualMeetEndRestrict_insideRead V (U ⊓ V) Z inf_le_right z T b

#print axioms nativeActualMeetEndToAtlasLocal
#print axioms nativeActualMeetEndToAtlasLocal_agree
end HigherReconstruction.D5ActualAffine
end
