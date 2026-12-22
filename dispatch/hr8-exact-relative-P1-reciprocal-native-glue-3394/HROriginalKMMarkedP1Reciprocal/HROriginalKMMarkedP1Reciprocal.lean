import HROriginalKMPrincipalRingScheme
import Mathlib.RingTheory.MvPolynomial.Basic

/-! The genuine two standard ratio charts of a relative projective line.
The second overlap arrow is obtained by inverting the *same* coordinate
in the first principal localization, with the base coefficients fixed. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (R : Type u) [CommRing R]

abbrev LineAffineRing := MvPolynomial Unit R

def lineX : LineAffineRing R := MvPolynomial.X ()

abbrev LineCommonRing := Localization.Away (lineX R)

def lineCommonRead : LineAffineRing R →+* LineCommonRing R :=
  algebraMap _ _

def lineCommonInv : LineCommonRing R :=
  IsLocalization.Away.invSelf (S := LineCommonRing R) (lineX R)

theorem lineCommon_mul_inv :
    lineCommonRead R (lineX R) * lineCommonInv R = 1 :=
  IsLocalization.Away.mul_invSelf (S := LineCommonRing R) (lineX R)

theorem lineCommonInv_unit : IsUnit (lineCommonInv R) :=
  isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (lineCommon_mul_inv R))

def lineOtherRead : LineAffineRing R →+* LineCommonRing R :=
  MvPolynomial.eval₂Hom ((lineCommonRead R).comp MvPolynomial.C) (fun _ => lineCommonInv R)

theorem lineOtherRead_scalar (t : R) :
    lineOtherRead R (MvPolynomial.C t) = lineCommonRead R (MvPolynomial.C t) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem lineOtherRead_x : lineOtherRead R (lineX R) = lineCommonInv R :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem lineOther_x_unit : IsUnit (lineOtherRead R (lineX R)) := by
  rw [lineOtherRead_x]
  exact lineCommonInv_unit R

def lineCommonFlip : LineCommonRing R →+* LineCommonRing R :=
  IsLocalization.Away.lift (S := LineCommonRing R) (g := lineOtherRead R)
    (lineX R) (lineOther_x_unit R)

theorem lineCommonFlip_read (t : LineAffineRing R) :
    lineCommonFlip R (lineCommonRead R t) = lineOtherRead R t :=
  IsLocalization.Away.lift_eq (S := LineCommonRing R) (g := lineOtherRead R)
    (lineX R) (lineOther_x_unit R) t

theorem lineCommonFlip_coeff (t : R) :
    lineCommonFlip R (lineCommonRead R (MvPolynomial.C t)) = lineCommonRead R (MvPolynomial.C t) := by
  rw [lineCommonFlip_read, lineOtherRead_scalar]

theorem lineCommonFlip_x :
    lineCommonFlip R (lineCommonRead R (lineX R)) = lineCommonInv R := by
  rw [lineCommonFlip_read, lineOtherRead_x]

theorem lineCommonFlip_inv :
    lineCommonFlip R (lineCommonInv R) = lineCommonRead R (lineX R) := by
  have h := congrArg (lineCommonFlip R) (lineCommon_mul_inv R)
  change lineCommonFlip R (lineCommonRead R (lineX R) * lineCommonInv R) = lineCommonFlip R 1 at h
  rw [map_mul, map_one, lineCommonFlip_x] at h
  exact (lineCommonInv_unit R).mul_left_cancel
    (h.trans ((mul_comm _ _).trans (lineCommon_mul_inv R)).symm)

private theorem lineCommonFlip_twice :
    (lineCommonFlip R).comp (lineCommonFlip R) = RingHom.id (LineCommonRing R) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (lineX R))
  change (lineCommonFlip R).comp ((lineCommonFlip R).comp (lineCommonRead R)) = lineCommonRead R
  apply MvPolynomial.ringHom_ext
  · intro t
    change lineCommonFlip R (lineCommonFlip R (lineCommonRead R (MvPolynomial.C t))) =
      lineCommonRead R (MvPolynomial.C t)
    rw [lineCommonFlip_coeff, lineCommonFlip_coeff]
  · intro j
    cases j
    change lineCommonFlip R (lineCommonFlip R (lineCommonRead R (lineX R))) =
      lineCommonRead R (lineX R)
    rw [lineCommonFlip_x, lineCommonFlip_inv]

def lineCommonFlipEquiv : LineCommonRing R ≃+* LineCommonRing R :=
  RingEquiv.ofRingHom (lineCommonFlip R) (lineCommonFlip R)
    (lineCommonFlip_twice R) (lineCommonFlip_twice R)

theorem lineCommonFlipEquiv_comp :
    (lineCommonFlipEquiv R).toRingHom.comp (lineCommonRead R) = lineOtherRead R := by
  apply RingHom.ext
  intro t
  exact lineCommonFlip_read R t

#print axioms lineCommon_mul_inv
#print axioms lineOtherRead_scalar
#print axioms lineOtherRead_x
#print axioms lineCommonFlip_inv
#print axioms lineCommonFlipEquiv
#print axioms lineCommonFlipEquiv_comp

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
