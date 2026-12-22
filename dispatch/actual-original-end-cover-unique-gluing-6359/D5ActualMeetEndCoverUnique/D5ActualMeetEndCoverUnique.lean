import D5ActualMeetEndCoverExists
import D5ActualMeetEndCoverSeparated

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u v
variable {X : Scheme.{u}}

/-- Unique gluing of the actual endomorphisms on a given cover of W. -/
theorem nativeActualMeetEnd_existsUnique_of_coverRestrictions
    (T : X.Modules) {I : Type v} (U : I → X.Opens) (W : X.Opens)
    (inc : ∀ i, U i ≤ W) (cover : W ≤ ⨆ i, U i)
    (a : ∀ i, End (nativeActualMeetCoefficientSheaf (U i) T))
    (agree : ∀ i j, nativeActualMeetEndRestrict (U i) (U i ⊓ U j) inf_le_left T (a i) =
      nativeActualMeetEndRestrict (U j) (U i ⊓ U j) inf_le_right T (a j)) :
    ∃! f : End (nativeActualMeetCoefficientSheaf W T),
      ∀ i, nativeActualMeetEndRestrict W (U i) (inc i) T f = a i := by
  obtain ⟨f, hf⟩ := nativeActualMeetEnd_exists_of_coverRestrictions T U W inc cover a agree
  refine ⟨f, hf, ?_⟩
  intro g hg
  exact nativeActualMeetEnd_eq_of_coverRestrictions T U W inc cover
    (fun i => (hg i).trans (hf i).symm)

#print axioms nativeActualMeetEnd_existsUnique_of_coverRestrictions
end HigherReconstruction.D5ActualAffine
end
