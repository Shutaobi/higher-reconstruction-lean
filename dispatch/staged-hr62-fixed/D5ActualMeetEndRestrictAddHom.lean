import D5ActualMeetEndGenuineRestrictFace
import D5ActualMeetEndInsideSeparated
import D5ActualMeetInsideEndReadRingHom

/-! The genuine restriction of the same local endomorphisms is additive,
checked on every inside read. Its underlying arrow is not changed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}}

def nativeActualMeetEndRestrictAddHom (W V : X.Opens) (h : V ≤ W) (T : X.Modules) :
    End (nativeActualMeetCoefficientSheaf W T) →+ End (nativeActualMeetCoefficientSheaf V T) := by
  let r := nativeActualMeetEndRestrict W V h T
  have read (Z : X.Opens) (hZ : Z ≤ V) (f : End (nativeActualMeetCoefficientSheaf W T)) :
      nativeActualMeetInsideEndReadRingHom V Z hZ T (r f) =
        nativeActualMeetInsideEndReadRingHom W Z (hZ.trans h) T f :=
    nativeActualMeetEndRestrict_insideRead W V Z h hZ T f
  exact
    { toFun := r
      map_zero' := by
        apply nativeActualMeetEnd_eq_of_insideReads V T
        intro Z hZ
        let E := nativeActualMeetInsideEndReadRingHom V Z hZ T
        let F := nativeActualMeetInsideEndReadRingHom W Z (hZ.trans h) T
        change E (r 0) = E 0
        exact (read Z hZ 0).trans (F.map_zero.trans E.map_zero.symm)
      map_add' f g := by
        apply nativeActualMeetEnd_eq_of_insideReads V T
        intro Z hZ
        let E := nativeActualMeetInsideEndReadRingHom V Z hZ T
        let F := nativeActualMeetInsideEndReadRingHom W Z (hZ.trans h) T
        change E (r (f + g)) = E (r f + r g)
        calc
          _ = F (f + g) := read Z hZ (f + g)
          _ = F f + F g := F.map_add f g
          _ = E (r f) + E (r g) := congrArg₂ (fun a b : NativeActualEndOnOpen T Z => a + b)
            (read Z hZ f).symm (read Z hZ g).symm
          _ = _ := (E.map_add (r f) (r g)).symm }

theorem nativeActualMeetEndRestrictAddHom_apply (W V : X.Opens) (h : V ≤ W)
    (T : X.Modules) (f : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualMeetEndRestrictAddHom W V h T f = nativeActualMeetEndRestrict W V h T f := rfl

#print axioms nativeActualMeetEndRestrictAddHom
#print axioms nativeActualMeetEndRestrictAddHom_apply
end HigherReconstruction.D5ActualAffine
end
