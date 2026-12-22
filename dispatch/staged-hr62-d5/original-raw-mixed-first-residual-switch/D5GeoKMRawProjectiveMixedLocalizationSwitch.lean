import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.Away.Basic

/-! On the actual Laurent chart obtained by inverting the product of
the specified marked coordinates, a coefficient substitution and a
partial reciprocal switch of the marked coordinates commute. The
inverse of X_j is represented by the literal erased product over J
times the inverse of the full product, not by a different chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch

open scoped BigOperators
universe u
variable (R : Type u) [CommRing R]

def denominator (J : Finset (Fin 4)) : MvPolynomial (Fin 4) R := ∏ j ∈ J, MvPolynomial.X j

abbrev Local (J : Finset (Fin 4)) := Localization.Away (denominator R J)

def openRead (J : Finset (Fin 4)) : MvPolynomial (Fin 4) R →+* Local R J := algebraMap _ _

def coordinate (J : Finset (Fin 4)) (j : Fin 4) : Local R J := openRead R J (MvPolynomial.X j)

def inverseCoordinate (J : Finset (Fin 4)) (j : Fin 4) : Local R J :=
  openRead R J (∏ k ∈ J.erase j, MvPolynomial.X k) *
    IsLocalization.Away.invSelf (S := Local R J) (denominator R J)

theorem coordinate_mul_inverse (J : Finset (Fin 4)) (j : Fin 4) (hj : j ∈ J) :
    coordinate R J j * inverseCoordinate R J j = 1 := by
  have h : (MvPolynomial.X j : MvPolynomial (Fin 4) R) * (∏ k ∈ J.erase j, MvPolynomial.X k) =
      denominator R J := Finset.mul_prod_erase _ _ hj
  calc
    _ = openRead R J ((MvPolynomial.X j : MvPolynomial (Fin 4) R) * (∏ k ∈ J.erase j, MvPolynomial.X k)) *
        IsLocalization.Away.invSelf (S := Local R J) (denominator R J) := by
      change openRead R J (MvPolynomial.X j) * (openRead R J (∏ k ∈ J.erase j, MvPolynomial.X k) *
          IsLocalization.Away.invSelf (S := Local R J) (denominator R J)) = _
      rw [map_mul, mul_assoc]
    _ = 1 := by
      rw [h]
      exact IsLocalization.Away.mul_invSelf (S := Local R J) (denominator R J)

private def switchVar (J L : Finset (Fin 4)) (j : Fin 4) : Local R J :=
  if j ∈ L then inverseCoordinate R J j else coordinate R J j

private def switchModel (J L : Finset (Fin 4)) : MvPolynomial (Fin 4) R →+* Local R J :=
  MvPolynomial.eval₂Hom ((openRead R J).comp MvPolynomial.C) (switchVar R J L)

private def switchVarComplement (J L : Finset (Fin 4)) (j : Fin 4) : Local R J :=
  if j ∈ L then coordinate R J j else inverseCoordinate R J j

private theorem switchModel_den_unit (J L : Finset (Fin 4)) :
    IsUnit (switchModel R J L (denominator R J)) := by
  refine isUnit_of_mul_eq_one _ (∏ j ∈ J, switchVarComplement R J L j) ?_
  simp only [denominator, map_prod, switchModel, MvPolynomial.eval₂Hom_X']
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j hj
  by_cases h : j ∈ L
  · simp only [switchVar, switchVarComplement, if_pos h]
    exact (mul_comm _ _).trans (coordinate_mul_inverse R J j hj)
  · simp only [switchVar, switchVarComplement, if_neg h]
    exact coordinate_mul_inverse R J j hj

def partialSwitch (J L : Finset (Fin 4)) : Local R J →+* Local R J :=
  IsLocalization.Away.lift (S := Local R J) (g := switchModel R J L)
    (denominator R J) (switchModel_den_unit R J L)

private theorem partialSwitch_read (J L : Finset (Fin 4)) (a : MvPolynomial (Fin 4) R) :
    partialSwitch R J L (openRead R J a) = switchModel R J L a :=
  IsLocalization.Away.lift_eq (S := Local R J) (g := switchModel R J L)
    (denominator R J) (switchModel_den_unit R J L) a

theorem partialSwitch_C (J L : Finset (Fin 4)) (a : R) :
    partialSwitch R J L (openRead R J (MvPolynomial.C a)) = openRead R J (MvPolynomial.C a) :=
  (partialSwitch_read R J L _).trans (MvPolynomial.eval₂Hom_C _ _ _)

theorem partialSwitch_coordinate (J L : Finset (Fin 4)) (j : Fin 4) :
    partialSwitch R J L (coordinate R J j) =
      if j ∈ L then inverseCoordinate R J j else coordinate R J j :=
  (partialSwitch_read R J L _).trans (MvPolynomial.eval₂Hom_X' _ _ _)

private theorem coefficientMap_den (α : R →+* R) (J : Finset (Fin 4)) :
    MvPolynomial.map α (denominator R J) = denominator R J := by
  simp only [denominator, map_prod, MvPolynomial.map_X]

private theorem coefficientModel_den_unit (α : R →+* R) (J : Finset (Fin 4)) :
    IsUnit (((openRead R J).comp (MvPolynomial.map α)) (denominator R J)) := by
  change IsUnit (openRead R J (MvPolynomial.map α (denominator R J)))
  rw [coefficientMap_den]
  exact IsLocalization.Away.algebraMap_isUnit (S := Local R J) (denominator R J)

def coefficientChange (α : R →+* R) (J : Finset (Fin 4)) : Local R J →+* Local R J :=
  IsLocalization.Away.lift (S := Local R J) (g := (openRead R J).comp (MvPolynomial.map α))
    (denominator R J) (coefficientModel_den_unit R α J)

private theorem coefficientChange_read (α : R →+* R) (J : Finset (Fin 4)) (a : MvPolynomial (Fin 4) R) :
    coefficientChange R α J (openRead R J a) = openRead R J (MvPolynomial.map α a) :=
  IsLocalization.Away.lift_eq (S := Local R J) (g := (openRead R J).comp (MvPolynomial.map α))
    (denominator R J) (coefficientModel_den_unit R α J) a

theorem coefficientChange_C (α : R →+* R) (J : Finset (Fin 4)) (a : R) :
    coefficientChange R α J (openRead R J (MvPolynomial.C a)) = openRead R J (MvPolynomial.C (α a)) := by
  rw [coefficientChange_read, MvPolynomial.map_C]

theorem coefficientChange_coordinate (α : R →+* R) (J : Finset (Fin 4)) (j : Fin 4) :
    coefficientChange R α J (coordinate R J j) = coordinate R J j := by
  rw [coordinate, coefficientChange_read, MvPolynomial.map_X]

theorem coefficientChange_inverseCoordinate (α : R →+* R) (J : Finset (Fin 4)) (j : Fin 4) (hj : j ∈ J) :
    coefficientChange R α J (inverseCoordinate R J j) = inverseCoordinate R J j := by
  have he := congrArg (coefficientChange R α J) (coordinate_mul_inverse R J j hj)
  change coefficientChange R α J (coordinate R J j * inverseCoordinate R J j) = coefficientChange R α J 1 at he
  rw [map_mul, map_one, coefficientChange_coordinate] at he
  exact (isUnit_of_mul_eq_one _ _ (coordinate_mul_inverse R J j hj)).mul_left_cancel
    (he.trans (coordinate_mul_inverse R J j hj).symm)

theorem coefficientChange_partialSwitch_commute (α : R →+* R) (J L : Finset (Fin 4)) (hL : L ⊆ J) :
    (coefficientChange R α J).comp (partialSwitch R J L) =
      (partialSwitch R J L).comp (coefficientChange R α J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change coefficientChange R α J (partialSwitch R J L (openRead R J (MvPolynomial.C a))) =
      partialSwitch R J L (coefficientChange R α J (openRead R J (MvPolynomial.C a)))
    rw [partialSwitch_C, coefficientChange_C, coefficientChange_C, partialSwitch_C]
  · intro j
    change coefficientChange R α J (partialSwitch R J L (coordinate R J j)) =
      partialSwitch R J L (coefficientChange R α J (coordinate R J j))
    rw [coefficientChange_coordinate, partialSwitch_coordinate]
    by_cases hj : j ∈ L
    · rw [if_pos hj, coefficientChange_inverseCoordinate R α J j (hL hj)]
    · rw [if_neg hj, coefficientChange_coordinate]

#print axioms coordinate_mul_inverse
#print axioms partialSwitch_C
#print axioms partialSwitch_coordinate
#print axioms coefficientChange_C
#print axioms coefficientChange_partialSwitch_commute

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch
