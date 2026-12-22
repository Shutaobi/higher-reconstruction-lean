import D5ActualTargetClosedOrigin
import HigherReconstruction.D5GeoSameCentralArc

/-! On the literal affine arc polynomial source the original completed
closed character sends x,y,z to zero and applies the constant term
to the genuine disk coefficients. Its value on each original b_i is
zero, before choosing any identification of the projective source. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot Weyl Singular
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

def nativeActualArcPolynomialResidue : Poly K →+* K :=
  ((residue c).comp (morphism c)).comp (Ideal.Quotient.mk (equation c))

theorem nativeActualArcPolynomialResidue_C (a : Base K) :
    nativeActualArcPolynomialResidue c (MvPolynomial.C a) = PowerSeries.constantCoeff a := by
  change residue c (morphism c (Ideal.Quotient.mk _ (MvPolynomial.C a))) = _
  rw [morphism_disk, residue_mk]
  change MvPowerSeries.coeff 0 (Section.axis a) = PowerSeries.coeff 0 a
  simpa only [Finsupp.single_zero] using Section.axis_coeff a 0

theorem nativeActualArcPolynomialResidue_X (q : Coord) :
    nativeActualArcPolynomialResidue c (MvPolynomial.X q) = 0 := by
  change residue c (morphism c (Ideal.Quotient.mk _ (MvPolynomial.X q))) = 0
  rw [morphism_mk, residue_mk, embed_X, MvPowerSeries.constantCoeff_X]

theorem nativeActualArcPolynomialResidue_oldRoot (r : Fin 5) :
    nativeActualArcPolynomialResidue c (MvPolynomial.C (diskArc c r)) = 0 :=
  (nativeActualArcPolynomialResidue_C c (diskArc c r)).trans (residue_coordinate c r)

#print axioms nativeActualArcPolynomialResidue_C
#print axioms nativeActualArcPolynomialResidue_X
#print axioms nativeActualArcPolynomialResidue_oldRoot
end HigherReconstruction.D5ActualAffine
end
