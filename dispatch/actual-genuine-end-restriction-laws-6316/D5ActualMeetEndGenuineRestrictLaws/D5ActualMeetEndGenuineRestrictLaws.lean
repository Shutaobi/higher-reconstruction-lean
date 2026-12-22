import D5ActualMeetEndGenuineRestrictFace
import D5ActualMeetEndInsideSeparated

/-! The genuine restriction of the original meet endomorphisms is
unital and transitive. Both comparisons use the same inside reads;
no inverse to the affine section comparison defines these arrows. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}}

theorem nativeActualMeetEndRestrict_self (W : X.Opens) (T : X.Modules)
    (f : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualMeetEndRestrict W W le_rfl T f = f := by
  apply nativeActualMeetEnd_eq_of_insideReads W T
  intro V hV
  exact nativeActualMeetEndRestrict_insideRead W W V le_rfl hV T f

theorem nativeActualMeetEndRestrict_comp (W V Z : X.Opens) (h : V ≤ W) (k : Z ≤ V)
    (T : X.Modules) (f : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualMeetEndRestrict V Z k T (nativeActualMeetEndRestrict W V h T f) =
      nativeActualMeetEndRestrict W Z (k.trans h) T f := by
  apply nativeActualMeetEnd_eq_of_insideReads Z T
  intro O hO
  calc
    _ = nativeActualMeetInsideEndRead V O (hO.trans k) T
        (nativeActualMeetEndRestrict W V h T f) :=
      nativeActualMeetEndRestrict_insideRead V Z O k hO T _
    _ = nativeActualMeetInsideEndRead W O ((hO.trans k).trans h) T f :=
      nativeActualMeetEndRestrict_insideRead W V O h (hO.trans k) T f
    _ = _ := (nativeActualMeetEndRestrict_insideRead W Z O (k.trans h) hO T f).symm

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

theorem nativeD5OriginalCechGenuineEndRestrict_self (K : Type u) [Field K] [CharZero K]
    (T : (literalSixChartScheme K).Modules) (s : Finset (Fin 6))
    (f : End (nativeD5OriginalCechCoefficientSheaf K T s)) :
    let A := nativeD5OriginalSixOrderedAtlas K
    let W := nativeAtlasFiniteIntersection A s
    nativeActualMeetEndRestrict W W
      (nativeAtlasFiniteIntersection_subset A (show s ⊆ s from fun _ h => h)) T f = f :=
  nativeActualMeetEndRestrict_self _ T f

theorem nativeD5OriginalCechGenuineEndRestrict_comp (K : Type u) [Field K] [CharZero K]
    (T : (literalSixChartScheme K).Modules) {s t v : Finset (Fin 6)}
    (hst : s ⊆ t) (htv : t ⊆ v)
    (f : End (nativeD5OriginalCechCoefficientSheaf K T s)) :
    let A := nativeD5OriginalSixOrderedAtlas K
    let W := nativeAtlasFiniteIntersection A s
    let V := nativeAtlasFiniteIntersection A t
    let Z := nativeAtlasFiniteIntersection A v
    nativeActualMeetEndRestrict V Z (nativeAtlasFiniteIntersection_subset A htv) T
      (nativeActualMeetEndRestrict W V (nativeAtlasFiniteIntersection_subset A hst) T f) =
    nativeActualMeetEndRestrict W Z
      (nativeAtlasFiniteIntersection_subset A (show s ⊆ v from fun _ h => htv (hst h))) T f :=
  nativeActualMeetEndRestrict_comp _ _ _ _ _ T f

#print axioms nativeActualMeetEndRestrict_self
#print axioms nativeActualMeetEndRestrict_comp
#print axioms nativeD5OriginalCechGenuineEndRestrict_self
#print axioms nativeD5OriginalCechGenuineEndRestrict_comp
end HigherReconstruction.D5ActualAffine
end
