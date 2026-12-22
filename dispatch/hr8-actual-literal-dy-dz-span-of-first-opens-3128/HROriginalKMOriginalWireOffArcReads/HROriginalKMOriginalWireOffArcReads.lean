import HROriginalKMOriginalWireArcEquation
import D5GeoKMOriginalFirstVWireSide
import D5ActualOriginalOffSectionAffineCoordinates

/-! All coefficients of the original wire on the actual affine arc:
read the literal signs for the two section deviations, not the
unshifted axes and not the derivative ideal. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalWireOffArcReads
open GenericDoubleRoot Weyl Singular HROriginalKMFiveRootPolynomial
open HROriginalKMOriginalWireArcEquation
open KMOverlap.UniversalSixth.HROriginalFirstVWireSide
universe u
variable {K : Type u} [Field K]

def arcWireDisk (c : K) : PowerSeries K →+* Surface c :=
  (Ideal.Quotient.mk (equation c)).comp MvPolynomial.C

def arcWireRoot (c : K) (j : Fin 5) : Surface c := arcWireDisk c (diskArc c j)
def arcWireZ (c : K) : Surface c := -Ideal.Quotient.mk (equation c) (MvPolynomial.X Coord.y)
def arcWireY (c : K) : Surface c := -Ideal.Quotient.mk (equation c) (MvPolynomial.X Coord.z)
def arcWireX (c i : K) : Surface c :=
  Ideal.Quotient.mk (equation c) (wireArcI i * MvPolynomial.X Coord.x)

def arcWireP (c : K) : Surface c :=
  arcWireZ c ^ 2 - sigmaFive (arcWireRoot c) 2 * arcWireZ c + sigmaFive (arcWireRoot c) 4
def arcWireS (c : K) : Surface c :=
  sigmaFive (arcWireRoot c) 1 * arcWireZ c - sigmaFive (arcWireRoot c) 3

private theorem arcCoeff_z (c : K) :
    Ideal.Quotient.mk (equation c) (wireArcCoeff c (KMOverlap.UniversalSixth.HROriginalWireBase.z K)) =
      arcWireZ c := by
  rw [wireArcCoeff_z, map_neg, arcWireZ]

theorem arcCoeff_sigma (c : K) (n : ℕ) :
    Ideal.Quotient.mk (equation c) (wireArcCoeff c (KMOverlap.UniversalSixth.HROriginalWireBase.sigma K n)) =
      sigmaFive (arcWireRoot c) n := by
  rw [wireArcCoeff_sigma]
  simp only [sigmaFive, map_sum, map_prod, wireArcMarks, arcWireRoot, arcWireDisk, RingHom.comp_apply]

theorem arcCoeff_P (c : K) :
    Ideal.Quotient.mk (equation c) (wireArcCoeff c (KMOverlap.UniversalSixth.HROriginalWireBase.p K)) =
      arcWireP c := by
  simp only [KMOverlap.UniversalSixth.HROriginalWireBase.p, map_add, map_sub,
    map_mul, map_pow, arcCoeff_z, arcCoeff_sigma, arcWireP]

theorem arcCoeff_S (c : K) :
    Ideal.Quotient.mk (equation c) (wireArcCoeff c (KMOverlap.UniversalSixth.HROriginalWireBase.s K)) =
      arcWireS c := by
  simp only [KMOverlap.UniversalSixth.HROriginalWireBase.s, map_sub, map_mul, arcCoeff_z, arcCoeff_sigma, arcWireS]

variable (c i : K) (hi : i ^ 2 = -1)

theorem arcWire_A_reads :
    wireToAffineArc c i hi (originalVWireSide K).a = arcWireX c i - arcWireP c := by
  change wireToAffineArc c i hi (Ideal.Quotient.mk _ (rawA K)) = _
  rw [wireToAffineArc_mk, rawA, map_sub, wireArcRaw_C, map_sub, wireArcRaw_X, arcCoeff_P, arcWireX]

theorem arcWire_B_reads :
    wireToAffineArc c i hi (originalVWireSide K).b = arcWireY c - arcWireS c := by
  change wireToAffineArc c i hi (Ideal.Quotient.mk _ (rawB K)) = _
  rw [wireToAffineArc_mk, rawB, map_sub, wireArcRaw_C, map_sub, wireArcRaw_Y, map_neg, arcCoeff_S, arcWireY]

theorem arcWire_C_reads :
    wireToAffineArc c i hi (originalVWireSide K).c = arcWireX c i + arcWireP c := by
  change wireToAffineArc c i hi (Ideal.Quotient.mk _ (rawC K)) = _
  rw [wireToAffineArc_mk, rawC, map_add, wireArcRaw_C, map_add, wireArcRaw_X, arcCoeff_P, arcWireX]

theorem arcWire_D_reads :
    wireToAffineArc c i hi (originalVWireSide K).e =
      arcWireZ c * (arcWireY c + arcWireS c) + 2 * sigmaFive (arcWireRoot c) 5 := by
  change wireToAffineArc c i hi (Ideal.Quotient.mk _ (rawD K)) = _
  rw [wireToAffineArc_mk, rawD]
  simp only [map_add, map_mul, map_ofNat, wireArcRaw_C, wireArcRaw_Y, map_neg,
    arcCoeff_z, arcCoeff_sigma, arcCoeff_S, arcWireY]

theorem arcWire_dy_reads :
    offSectionDy c = -(arcWireZ c + arcWireRoot c 0 ^ 2) := by
  change (Ideal.Quotient.mk (equation c))
    (MvPolynomial.X Coord.y - MvPolynomial.C ((diskArc c 0) ^ 2)) = _
  simp only [map_sub, map_pow, arcWireZ, arcWireRoot, arcWireDisk, RingHom.comp_apply]
  ring

theorem arcWire_dz_reads :
    offSectionDz c = -(arcWireY c + arcWireRoot c 2 * arcWireRoot c 3 * arcWireRoot c 4) := by
  change (Ideal.Quotient.mk (equation c))
    (MvPolynomial.X Coord.z - MvPolynomial.C (diskArc c 2 * diskArc c 3 * diskArc c 4)) = _
  simp only [map_sub, map_mul, arcWireY, arcWireRoot, arcWireDisk, RingHom.comp_apply]
  ring

#print axioms arcWire_A_reads
#print axioms arcWire_B_reads
#print axioms arcWire_C_reads
#print axioms arcWire_D_reads
#print axioms arcWire_dy_reads
#print axioms arcWire_dz_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalWireOffArcReads
