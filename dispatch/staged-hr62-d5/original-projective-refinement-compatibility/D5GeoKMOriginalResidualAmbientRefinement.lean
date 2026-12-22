import D5GeoKMOriginalResidualAmbientTriple

/-! Restricting an original projective affine overlap from J to a
larger switch set J' preserves old coordinates and their genuine
inverses. In particular pair flips restrict to the maps used on the
common overlap of three original chart domains. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal
open scoped BigOperators
variable (K : Type u) [Field K]

private theorem refinement_den_unit (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    IsUnit (ambientOpen K J' (switchDenominator K J)) := by
  let a := ambientOpen K J' (switchDenominator K J)
  let b := ∏ j ∈ J, inverseRatioCoordinate K J' j
  have e : a * b = 1 := by
    change ambientOpen K J' (switchDenominator K J) *
      (∏ j ∈ J, inverseRatioCoordinate K J' j) = 1
    simp only [switchDenominator, map_prod]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j hj
    exact ratioCoordinate_mul_inverse K J' j (h hj)
  exact ⟨⟨a, b, e, (mul_comm _ _).trans e⟩, rfl⟩

def ambientOverlapRefinement (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    AmbientOverlap K J →+* AmbientOverlap K J' :=
  IsLocalization.Away.lift (S := AmbientOverlap K J) (g := ambientOpen K J')
    (switchDenominator K J) (refinement_den_unit K J J' h)

theorem ambientOverlapRefinement_read (J J' : Finset (Fin 4)) (h : J ⊆ J') (a : Ambient K) :
    ambientOverlapRefinement K J J' h (ambientOpen K J a) = ambientOpen K J' a :=
  IsLocalization.Away.lift_eq (S := AmbientOverlap K J) (g := ambientOpen K J')
    (switchDenominator K J) (refinement_den_unit K J J' h) a

theorem ambientOverlapRefinement_ratio (J J' : Finset (Fin 4)) (h : J ⊆ J') (j : Fin 4) :
    ambientOverlapRefinement K J J' h (ratioCoordinate K J j) = ratioCoordinate K J' j :=
  ambientOverlapRefinement_read K J J' h (MvPolynomial.X j)

theorem ambientOverlapRefinement_inverse (J J' : Finset (Fin 4)) (h : J ⊆ J') (j : Fin 4)
    (hj : j ∈ J) :
    ambientOverlapRefinement K J J' h (inverseRatioCoordinate K J j) = inverseRatioCoordinate K J' j := by
  let v := ambientOverlapRefinement K J J' h (inverseRatioCoordinate K J j)
  have he : ratioCoordinate K J' j * v = 1 := by
    have hh := congrArg (ambientOverlapRefinement K J J' h) (ratioCoordinate_mul_inverse K J j hj)
    rw [map_mul, map_one, ambientOverlapRefinement_ratio] at hh
    exact hh
  change v = inverseRatioCoordinate K J' j
  calc
    _ = v * (ratioCoordinate K J' j * inverseRatioCoordinate K J' j) := by
      rw [ratioCoordinate_mul_inverse K J' j (h hj), mul_one]
    _ = inverseRatioCoordinate K J' j * (ratioCoordinate K J' j * v) := by ac_rfl
    _ = _ := by rw [he, mul_one]

theorem ambientOverlapRefinement_switch (J J' L : Finset (Fin 4)) (h : J ⊆ J') (hL : L ⊆ J) :
    (ambientOverlapRefinement K J J' h).comp (partialAmbientSwitch K J L) =
      (partialAmbientSwitch K J' L).comp (ambientOverlapRefinement K J J' h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change ambientOverlapRefinement K J J' h
      (partialAmbientSwitch K J L (ambientOpen K J (MvPolynomial.C a))) =
        partialAmbientSwitch K J' L (ambientOverlapRefinement K J J' h
          (ambientOpen K J (MvPolynomial.C a)))
    rw [partialAmbientSwitch_C, ambientOverlapRefinement_read, ambientOverlapRefinement_read,
      partialAmbientSwitch_C]
  · intro j
    change ambientOverlapRefinement K J J' h (partialAmbientSwitch K J L (ratioCoordinate K J j)) =
      partialAmbientSwitch K J' L (ambientOverlapRefinement K J J' h (ratioCoordinate K J j))
    rw [partialAmbientSwitch_ratio, ambientOverlapRefinement_ratio, partialAmbientSwitch_ratio]
    by_cases hj : j ∈ L
    · simp only [partiallySwitchedCoordinate, if_pos hj]
      exact ambientOverlapRefinement_inverse K J J' h j (hL hj)
    · simp only [partiallySwitchedCoordinate, if_neg hj]
      exact ambientOverlapRefinement_ratio K J J' h j

#print axioms ambientOverlapRefinement_read
#print axioms ambientOverlapRefinement_ratio
#print axioms ambientOverlapRefinement_inverse
#print axioms ambientOverlapRefinement_switch

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
