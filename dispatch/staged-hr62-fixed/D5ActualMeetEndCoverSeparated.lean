import D5ActualMeetEndGenuineRestrictFace
import D5ActualMeetEndInsideSeparated
import D5ActualModuleSectionsGluing

/-! Separatedness only: genuine meet ends agreeing on the opens of a
cover of W agree on W. To test an end on Z ≤ W, intersect every open
of the cover with Z and use separatedness of the same T sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u v
variable {X : Scheme.{u}}

theorem nativeActualMeetEnd_eq_of_coverRestrictions (T : X.Modules) {I : Type v}
    (U : I → X.Opens) (W : X.Opens) (inc : ∀ i, U i ≤ W) (cover : W ≤ ⨆ i, U i)
    {f g : End (nativeActualMeetCoefficientSheaf W T)}
    (agree : ∀ i, nativeActualMeetEndRestrict W (U i) (inc i) T f =
      nativeActualMeetEndRestrict W (U i) (inc i) T g) :
    f = g := by
  apply nativeActualMeetEnd_eq_of_insideReads W T
  intro Z hZ
  apply LinearMap.ext
  intro x
  let A (i : I) : X.Opens := Z ⊓ U i
  have cov : Z ≤ ⨆ i, A i := by
    intro p hp
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cover (hZ hp))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ⟨hp, hi⟩⟩
  apply nativeActualModuleSections_eq_of_restrictions T A Z (fun _ => inf_le_left) cov
  intro i
  let q : A i ≤ Z := inf_le_left
  let j : A i ≤ U i := inf_le_right
  let r := nativeActualSectionsRestriction Z (A i) q T
  have here : nativeActualMeetInsideEndRead W (A i) (q.trans hZ) T f =
      nativeActualMeetInsideEndRead W (A i) (q.trans hZ) T g := by
    calc
      _ = nativeActualMeetInsideEndRead (U i) (A i) j T
          (nativeActualMeetEndRestrict W (U i) (inc i) T f) :=
        (nativeActualMeetEndRestrict_insideRead W (U i) (A i) (inc i) j T f).symm
      _ = nativeActualMeetInsideEndRead (U i) (A i) j T
          (nativeActualMeetEndRestrict W (U i) (inc i) T g) :=
        congrArg (fun e : End (nativeActualMeetCoefficientSheaf (U i) T) =>
          nativeActualMeetInsideEndRead (U i) (A i) j T e) (agree i)
      _ = _ := nativeActualMeetEndRestrict_insideRead W (U i) (A i) (inc i) j T g
  change r (nativeActualMeetInsideEndRead W Z hZ T f x) =
    r (nativeActualMeetInsideEndRead W Z hZ T g x)
  calc
    _ = nativeActualMeetInsideEndRead W (A i) (q.trans hZ) T f (r x) :=
      (nativeActualMeetInsideEndRead_natural W Z (A i) hZ q T f x).symm
    _ = nativeActualMeetInsideEndRead W (A i) (q.trans hZ) T g (r x) :=
      LinearMap.congr_fun here (r x)
    _ = _ := nativeActualMeetInsideEndRead_natural W Z (A i) hZ q T g x

#print axioms nativeActualMeetEnd_eq_of_coverRestrictions
end HigherReconstruction.D5ActualAffine
end
