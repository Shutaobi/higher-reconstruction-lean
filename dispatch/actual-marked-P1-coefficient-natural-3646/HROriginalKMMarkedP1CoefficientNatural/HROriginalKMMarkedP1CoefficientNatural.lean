import HROriginalKMMarkedP1Reciprocal

/-! The standard projective-line reciprocal overlap is natural under
the actual substitution of the base coefficients. Both original chart
legs are retained and the original inverse goes to the literal inverse. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable {R B : Type u} [CommRing R] [CommRing B] (s : R →+* B)

def lineAffineBaseMap : LineAffineRing R →+* LineAffineRing B := MvPolynomial.map s

theorem lineAffineBaseMap_x : lineAffineBaseMap s (lineX R) = lineX B :=
  MvPolynomial.map_X _ _

private theorem lineCommonBaseMap_unit :
    IsUnit (((lineCommonRead B).comp (lineAffineBaseMap s)) (lineX R)) := by
  change IsUnit (lineCommonRead B (lineAffineBaseMap s (lineX R)))
  rw [lineAffineBaseMap_x]
  exact isUnit_of_mul_eq_one _ _ (lineCommon_mul_inv B)

def lineCommonBaseMap : LineCommonRing R →+* LineCommonRing B :=
  IsLocalization.Away.lift (S := LineCommonRing R) (g := (lineCommonRead B).comp (lineAffineBaseMap s))
    (lineX R) (lineCommonBaseMap_unit s)

theorem lineCommonBaseMap_left :
    (lineCommonBaseMap s).comp (lineCommonRead R) = (lineCommonRead B).comp (lineAffineBaseMap s) := by
  apply RingHom.ext
  intro x
  exact IsLocalization.Away.lift_eq (S := LineCommonRing R) (g := (lineCommonRead B).comp (lineAffineBaseMap s))
    (lineX R) (lineCommonBaseMap_unit s) x

theorem lineCommonBaseMap_inv : lineCommonBaseMap s (lineCommonInv R) = lineCommonInv B := by
  have hx : lineCommonBaseMap s (lineCommonRead R (lineX R)) = lineCommonRead B (lineX B) :=
    (DFunLike.congr_fun (lineCommonBaseMap_left s) (lineX R)).trans (congrArg (lineCommonRead B) (lineAffineBaseMap_x s))
  have h := congrArg (lineCommonBaseMap s) (lineCommon_mul_inv R)
  change lineCommonBaseMap s (lineCommonRead R (lineX R) * lineCommonInv R) = lineCommonBaseMap s 1 at h
  rw [map_mul, map_one, hx] at h
  exact (isUnit_of_mul_eq_one _ _ (lineCommon_mul_inv B)).mul_left_cancel (h.trans (lineCommon_mul_inv B).symm)

theorem lineCommonBaseMap_right :
    (lineCommonBaseMap s).comp (lineOtherRead R) = (lineOtherRead B).comp (lineAffineBaseMap s) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    change lineCommonBaseMap s (lineOtherRead R (MvPolynomial.C x)) =
      lineOtherRead B (lineAffineBaseMap s (MvPolynomial.C x))
    rw [lineOtherRead_scalar, lineAffineBaseMap, MvPolynomial.map_C, lineOtherRead_scalar]
    exact (DFunLike.congr_fun (lineCommonBaseMap_left s) (MvPolynomial.C x)).trans
      (congrArg (lineCommonRead B) (MvPolynomial.map_C _ _))
  · intro j
    cases j
    change lineCommonBaseMap s (lineOtherRead R (lineX R)) = lineOtherRead B (lineAffineBaseMap s (lineX R))
    rw [lineOtherRead_x, lineAffineBaseMap_x, lineOtherRead_x, lineCommonBaseMap_inv]

#print axioms lineAffineBaseMap_x
#print axioms lineCommonBaseMap_left
#print axioms lineCommonBaseMap_inv
#print axioms lineCommonBaseMap_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
