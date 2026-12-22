import D5ActualFunctionalRankOneOnOpen
import D5ActualMeetEndGenuineRestrictFace
import D5ActualMeetEndInsideSeparated
import D5ActualMeetEndModuleSheaf

/-! The rank-one evaluation of one actual global functional commutes
with the literal restriction of the same End sheaf, without choosing
independent endomorphisms or a new scalar on the overlap. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {T : X.Modules}

theorem nativeActualMeetFunctionalRankOne_restrict (W V : X.Opens) (h : V ≤ W)
    (p : T ⟶ nativeStructureModule X) (m : chartSections W T) :
    nativeActualMeetEndRestrict W V h T (nativeActualMeetFunctionalRankOne W p m) =
      nativeActualMeetFunctionalRankOne V p (nativeActualSectionsRestriction W V h T m) := by
  apply nativeActualMeetEnd_eq_of_insideReads V T
  intro Z hZ
  let f := nativeActualMeetFunctionalRankOne W p m
  let mV := nativeActualSectionsRestriction W V h T m
  calc
    _ = nativeActualMeetInsideEndRead W Z (hZ.trans h) T f :=
      nativeActualMeetEndRestrict_insideRead W V Z h hZ T f
    _ = nativeActualFunctionalRankOneAt Z p (nativeActualSectionsRestriction W Z (hZ.trans h) T m) :=
      nativeActualMeetFunctionalRankOne_insideRead W Z (hZ.trans h) p m
    _ = nativeActualFunctionalRankOneAt Z p (nativeActualSectionsRestriction V Z hZ T mV) :=
      congrArg (nativeActualFunctionalRankOneAt Z p)
        (nativeActualSectionsRestriction_comp_apply W V Z h hZ T m)
    _ = _ := (nativeActualMeetFunctionalRankOne_insideRead V Z hZ p mV).symm

theorem nativeActualEndSheafFunctionalRankOne_restrict (W V : X.Opens) (h : V ≤ W)
    (p : T ⟶ nativeStructureModule X) (m : chartSections W T) :
    ((nativeActualMeetEndModuleSheaf T).val.presheaf.map (homOfLE h).op
      (nativeActualMeetFunctionalRankOne W p m) : End (nativeActualMeetCoefficientSheaf V T)) =
      nativeActualMeetFunctionalRankOne V p (nativeActualSectionsRestriction W V h T m) :=
  (nativeActualMeetEndModuleSheaf_restrict T h (nativeActualMeetFunctionalRankOne W p m)).trans
    (nativeActualMeetFunctionalRankOne_restrict W V h p m)

#print axioms nativeActualMeetFunctionalRankOne_restrict
#print axioms nativeActualEndSheafFunctionalRankOne_restrict
end HigherReconstruction.D5ActualAffine
end
