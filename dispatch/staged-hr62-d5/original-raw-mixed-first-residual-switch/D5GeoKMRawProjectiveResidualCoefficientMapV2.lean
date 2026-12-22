import D5GeoKMRawProjectiveMixedLocalizationSwitch

/-! Normalized residual switches commute with a *change of coefficient
ring*, not only with an endomorphism of one coefficient ring. In
particular this applies to restriction to the literal first reciprocal
overlap after choosing any residual product open. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch

universe u v
variable (R : Type u) [CommRing R] (S : Type v) [CommRing S]

private theorem residualCoefficientMap_denominator (α : R →+* S) (J : Finset (Fin 4)) :
    MvPolynomial.map α (denominator R J) = denominator S J := by
  rw [denominator, map_prod]
  simp only [MvPolynomial.map_X, denominator]

private theorem residualCoefficientMap_unit (α : R →+* S) (J : Finset (Fin 4)) :
    IsUnit ((openRead S J).comp (MvPolynomial.map α) (denominator R J)) := by
  change IsUnit (openRead S J (MvPolynomial.map α (denominator R J)))
  rw [residualCoefficientMap_denominator]
  exact IsLocalization.Away.algebraMap_isUnit (S := Local S J) (denominator S J)

def residualCoefficientMap (α : R →+* S) (J : Finset (Fin 4)) : Local R J →+* Local S J :=
  IsLocalization.Away.lift (S := Local R J) (g := (openRead S J).comp (MvPolynomial.map α))
    (denominator R J) (residualCoefficientMap_unit R S α J)

theorem residualCoefficientMap_read (α : R →+* S) (J : Finset (Fin 4)) (a : MvPolynomial (Fin 4) R) :
    residualCoefficientMap R S α J (openRead R J a) = openRead S J (MvPolynomial.map α a) :=
  IsLocalization.Away.lift_eq (S := Local R J) (g := (openRead S J).comp (MvPolynomial.map α))
    (denominator R J) (residualCoefficientMap_unit R S α J) a

private theorem residualCoefficientMap_C (α : R →+* S) (J : Finset (Fin 4)) (a : R) :
    residualCoefficientMap R S α J (openRead R J (MvPolynomial.C a)) = openRead S J (MvPolynomial.C (α a)) := by
  rw [residualCoefficientMap_read, MvPolynomial.map_C]

theorem residualCoefficientMap_coordinate (α : R →+* S) (J : Finset (Fin 4)) (j : Fin 4) :
    residualCoefficientMap R S α J (coordinate R J j) = coordinate S J j := by
  change residualCoefficientMap R S α J (openRead R J (MvPolynomial.X j)) = openRead S J (MvPolynomial.X j)
  rw [residualCoefficientMap_read, MvPolynomial.map_X]

private theorem residualCoefficientMap_inverseCoordinate (α : R →+* S) (J : Finset (Fin 4))
    (j : Fin 4) (hJ : j ∈ J) :
    residualCoefficientMap R S α J (inverseCoordinate R J j) = inverseCoordinate S J j := by
  have h := congrArg (residualCoefficientMap R S α J) (coordinate_mul_inverse R J j hJ)
  change residualCoefficientMap R S α J (coordinate R J j * inverseCoordinate R J j) =
    residualCoefficientMap R S α J 1 at h
  rw [map_mul, map_one, residualCoefficientMap_coordinate] at h
  have hS := coordinate_mul_inverse S J j hJ
  exact (isUnit_of_mul_eq_one _ _ hS).mul_left_cancel (h.trans hS.symm)

theorem residualCoefficientMap_same_switch (α : R →+* S) (J L : Finset (Fin 4)) (hL : L ⊆ J) :
    (residualCoefficientMap R S α J).comp (partialSwitch R J L) =
      (partialSwitch S J L).comp (residualCoefficientMap R S α J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change residualCoefficientMap R S α J (partialSwitch R J L (openRead R J (MvPolynomial.C a))) =
      partialSwitch S J L (residualCoefficientMap R S α J (openRead R J (MvPolynomial.C a)))
    simp only [partialSwitch_C, residualCoefficientMap_C]
  · intro j
    change residualCoefficientMap R S α J (partialSwitch R J L (coordinate R J j)) =
      partialSwitch S J L (residualCoefficientMap R S α J (coordinate R J j))
    rw [partialSwitch_coordinate R J L j, residualCoefficientMap_coordinate, partialSwitch_coordinate S J L j]
    by_cases hj : j ∈ L
    · simp only [if_pos hj]
      exact residualCoefficientMap_inverseCoordinate R S α J j (hL hj)
    · simp only [if_neg hj, residualCoefficientMap_coordinate]

#print axioms residualCoefficientMap_read
#print axioms residualCoefficientMap_coordinate
#print axioms residualCoefficientMap_same_switch

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch
