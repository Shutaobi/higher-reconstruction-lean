import D5ActualOriginalEndCechTopCohTwoClass

/-! Every element of the literal original degree-two Čech quotient
comes from an actual closed cochain of that same End sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

private theorem degreeTwo_cast_quotient_surjective {A B : Type u} (r : Setoid A)
    (h : Quotient r = B) :
    Function.Surjective (fun x : A => cast h (Quotient.mk r x)) := by
  cases h
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨x, rfl⟩

variable (K : Type u) [Field K] [CharZero K] (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalEndCechTopCohTwoClass_surjective :
    Function.Surjective (nativeD5OriginalEndCechTopCohTwoClass K T) :=
  degreeTwo_cast_quotient_surjective
    (Submodule.quotientRel (nativeD5OriginalEndCechTopBoundaryTwo K T))
    (nativeD5OriginalEndCechTopCohTwo_eq_raw K T).symm

#print axioms nativeD5OriginalEndCechTopCohTwoClass_surjective
end HigherReconstruction.D5ActualAffine
end
