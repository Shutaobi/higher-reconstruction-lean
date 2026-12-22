import D5ActualMeetEndLocalFamily
import D5ActualAtlasEndGlueWithinNatural
import D5ActualAtlasLocalEndMeetLift
import D5ActualMeetEndInsideSeparated

/-! Existence for one matching family on the actual cover of W.
The inside actions glue using the same T, and the resulting local
action is realized as an end of C_W(T). No uniqueness argument here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u v
variable {X : Scheme.{u}}

theorem nativeActualMeetEnd_exists_of_coverRestrictions (T : X.Modules) {I : Type v}
    (U : I → X.Opens) (W : X.Opens) (inc : ∀ i, U i ≤ W) (cover : W ≤ ⨆ i, U i)
    (a : ∀ i, End (nativeActualMeetCoefficientSheaf (U i) T))
    (agree : ∀ i j, nativeActualMeetEndRestrict (U i) (U i ⊓ U j) inf_le_left T (a i) =
      nativeActualMeetEndRestrict (U j) (U i ⊓ U j) inf_le_right T (a j)) :
    ∃ f : End (nativeActualMeetCoefficientSheaf W T),
      ∀ i, nativeActualMeetEndRestrict W (U i) (inc i) T f = a i := by
  let P (i : I) := nativeActualMeetEndToAtlasLocal (U i) T (a i)
  let q (i j : I) : AtlasLocalEndsAgree (P i) (P j) :=
    nativeActualMeetEndToAtlasLocal_agree T (a i) (a j) (agree i j)
  let L := nativeActualAtlasEnd_gluedWithin W U cover T P q
  refine ⟨L.meetEnd, ?_⟩
  intro i
  apply nativeActualMeetEnd_eq_of_insideReads (U i) T
  intro Z hZ
  let h : Z ≤ W := hZ.trans (inc i)
  calc
    _ = nativeActualMeetInsideEndRead W Z h T L.meetEnd :=
      nativeActualMeetEndRestrict_insideRead W (U i) Z (inc i) hZ T L.meetEnd
    _ = L.on Z h := L.meetEnd_inside_read Z h
    _ = (P i).on Z hZ := by
      apply LinearMap.ext
      intro x
      exact nativeActualAtlasEnd_gluedWithin_restrict W U cover T P q i Z h hZ x
    _ = _ := rfl

#print axioms nativeActualMeetEnd_exists_of_coverRestrictions
end HigherReconstruction.D5ActualAffine
end
