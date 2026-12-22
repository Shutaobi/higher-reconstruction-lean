import D5GeoKMRawProjectiveMixedLocalizationSwitch

/-! Extend a residual ratio intersection indexed by J to the larger
intersection indexed by J'. This is a literal principal-open
restriction at the product of the additional coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch

universe u
variable (R : Type u) [CommRing R]

theorem residualRefinement_denominator (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    denominator R J' = denominator R J * denominator R (J' \ J) := by
  have h₀ : J' = (J' \ J) ∪ J := by
    ext j
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hj
      by_cases hj₀ : j ∈ J
      · exact Or.inr hj₀
      · exact Or.inl ⟨hj, hj₀⟩
    · rintro (⟨hj, _⟩ | hj)
      · exact hj
      · exact h hj
  have h₁ : Disjoint (J' \ J) J := Finset.disjoint_left.mpr (fun _ hj hk => (Finset.mem_sdiff.mp hj).2 hk)
  calc
    _ = denominator R ((J' \ J) ∪ J) := congrArg (denominator R) h₀
    _ = denominator R (J' \ J) * denominator R J := Finset.prod_union h₁
    _ = _ := mul_comm _ _

private theorem residualRefinement_image_unit (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    IsUnit (openRead R J' (denominator R J)) :=
  IsLocalization.Away.isUnit_of_dvd (S := Local R J') (denominator R J')
    ⟨denominator R (J' \ J), residualRefinement_denominator R J J' h⟩

def residualRefinement (J J' : Finset (Fin 4)) (h : J ⊆ J') : Local R J →+* Local R J' :=
  IsLocalization.Away.lift (S := Local R J) (g := openRead R J') (denominator R J)
    (residualRefinement_image_unit R J J' h)

theorem residualRefinement_read (J J' : Finset (Fin 4)) (h : J ⊆ J')
    (x : MvPolynomial (Fin 4) R) : residualRefinement R J J' h (openRead R J x) = openRead R J' x :=
  IsLocalization.Away.lift_eq (S := Local R J) (g := openRead R J') (denominator R J)
    (residualRefinement_image_unit R J J' h) x

theorem residualRefinement_coordinate (J J' : Finset (Fin 4)) (h : J ⊆ J') (j : Fin 4) :
    residualRefinement R J J' h (coordinate R J j) = coordinate R J' j :=
  residualRefinement_read R J J' h (MvPolynomial.X j)

theorem residualRefinement_comp (J J' J'' : Finset (Fin 4)) (h : J ⊆ J') (h' : J' ⊆ J'') :
    (residualRefinement R J' J'' h').comp (residualRefinement R J J' h) =
      residualRefinement R J J'' (fun _ hj => h' (h hj)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply RingHom.ext
  intro x
  change residualRefinement R J' J'' h' (residualRefinement R J J' h (openRead R J x)) =
    residualRefinement R J J'' (fun _ hj => h' (h hj)) (openRead R J x)
  rw [residualRefinement_read, residualRefinement_read, residualRefinement_read]

private theorem residualRefinement_inverse (J J' : Finset (Fin 4)) (h : J ⊆ J') (j : Fin 4) (hj : j ∈ J) :
    residualRefinement R J J' h (inverseCoordinate R J j) = inverseCoordinate R J' j := by
  let f := residualRefinement R J J' h
  have hh := congrArg f (coordinate_mul_inverse R J j hj)
  change f (coordinate R J j * inverseCoordinate R J j) = f 1 at hh
  rw [map_mul, map_one, residualRefinement_coordinate] at hh
  have he := coordinate_mul_inverse R J' j (h hj)
  exact (isUnit_of_mul_eq_one _ _ he).mul_left_cancel (hh.trans he.symm)

theorem residualRefinement_switch (J J' L : Finset (Fin 4)) (h : J ⊆ J') (hL : L ⊆ J) :
    (residualRefinement R J J' h).comp (partialSwitch R J L) =
      (partialSwitch R J' L).comp (residualRefinement R J J' h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change residualRefinement R J J' h (partialSwitch R J L (openRead R J (MvPolynomial.C a))) =
      partialSwitch R J' L (residualRefinement R J J' h (openRead R J (MvPolynomial.C a)))
    simp only [partialSwitch_C, residualRefinement_read]
  · intro j
    change residualRefinement R J J' h (partialSwitch R J L (coordinate R J j)) =
      partialSwitch R J' L (residualRefinement R J J' h (coordinate R J j))
    rw [partialSwitch_coordinate R J L j, residualRefinement_coordinate, partialSwitch_coordinate R J' L j]
    by_cases hj : j ∈ L
    · simp only [if_pos hj]
      exact residualRefinement_inverse R J J' h j (hL hj)
    · simp only [if_neg hj, residualRefinement_coordinate]

#print axioms residualRefinement_read
#print axioms residualRefinement_comp
#print axioms residualRefinement_switch

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch
