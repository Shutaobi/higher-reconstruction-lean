import D5ActualOriginalArcPolynomialResidue
import HROriginalKMOriginalWireArcEquation

/-! On the entire original wire quotient, not just a base parameter
ring, the character pulled from the actual affine arc/complete origin
is always the same coordinate-zero evaluation. In particular neither
the arc parameter nor the chosen square root enters this origin. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalWireArcEquation
open GenericDoubleRoot Weyl Singular
universe u
variable {K : Type u} [Field K]

def nativeActualWireCoefficientsZero : HROriginalWireBase.Coeff K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (0 : Option (Fin 5) → K)

def nativeActualWireRawZero : HROriginalWireBase.Raw K →+* K :=
  MvPolynomial.eval₂Hom nativeActualWireCoefficientsZero (0 : Bool → K)

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeActualWireArcCoeff_residue :
    (nativeActualArcPolynomialResidue c).comp (wireArcCoeff c) = nativeActualWireCoefficientsZero := by
  apply MvPolynomial.ringHom_ext
  · intro k
    change nativeActualArcPolynomialResidue c (wireArcCoeff c (MvPolynomial.C k)) =
      nativeActualWireCoefficientsZero (MvPolynomial.C k)
    simp only [wireArcCoeff, nativeActualWireCoefficientsZero, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      nativeActualArcPolynomialResidue_C, PowerSeries.constantCoeff_C, RingHom.id_apply]
  · intro q
    change nativeActualArcPolynomialResidue c (wireArcCoeff c (MvPolynomial.X q)) =
      nativeActualWireCoefficientsZero (MvPolynomial.X q)
    rw [nativeActualWireCoefficientsZero, MvPolynomial.eval₂Hom_X']
    cases q with
    | none =>
      change nativeActualArcPolynomialResidue c (wireArcCoeff c (HROriginalWireBase.z K)) = 0
      rw [wireArcCoeff_z, map_neg, nativeActualArcPolynomialResidue_X, neg_zero]
    | some j =>
      change nativeActualArcPolynomialResidue c (wireArcCoeff c (HROriginalWireBase.root K j)) = 0
      rw [wireArcCoeff_root]
      exact nativeActualArcPolynomialResidue_oldRoot c j

theorem nativeActualWireArcRaw_residue :
    (nativeActualArcPolynomialResidue c).comp (wireArcRaw c i) = nativeActualWireRawZero := by
  apply MvPolynomial.ringHom_ext
  · intro k
    change nativeActualArcPolynomialResidue c (wireArcRaw c i (MvPolynomial.C k)) =
      nativeActualWireRawZero (MvPolynomial.C k)
    rw [wireArcRaw_C, nativeActualWireRawZero, MvPolynomial.eval₂Hom_C]
    exact DFunLike.congr_fun (nativeActualWireArcCoeff_residue c) k
  · intro b
    change nativeActualArcPolynomialResidue c (wireArcRaw c i (MvPolynomial.X b)) =
      nativeActualWireRawZero (MvPolynomial.X b)
    rw [nativeActualWireRawZero, MvPolynomial.eval₂Hom_X']
    cases b
    · change nativeActualArcPolynomialResidue c (wireArcRaw c i (HROriginalWireBase.x K)) = 0
      rw [wireArcRaw_X, map_mul, nativeActualArcPolynomialResidue_X, mul_zero]
    · change nativeActualArcPolynomialResidue c (wireArcRaw c i (HROriginalWireBase.y K)) = 0
      rw [wireArcRaw_Y, map_neg, nativeActualArcPolynomialResidue_X, neg_zero]

def nativeActualWireFromCompletedResidue : HROriginalWireBase.Surface K →+* K :=
  ((residue c).comp (morphism c)).comp (wireToAffineArc c i hi)

theorem nativeActualWireFromCompletedResidue_mk (a : HROriginalWireBase.Raw K) :
    nativeActualWireFromCompletedResidue c i hi (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) a) =
      nativeActualWireRawZero a := by
  change residue c (morphism c
    (wireToAffineArc c i hi (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) a))) = _
  rw [wireToAffineArc_mk]
  exact DFunLike.congr_fun (nativeActualWireArcRaw_residue c i) a

theorem nativeActualWireFromCompletedResidue_same (d j : K) (hj : j ^ 2 = -1) :
    nativeActualWireFromCompletedResidue c i hi = nativeActualWireFromCompletedResidue d j hj := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  exact (nativeActualWireFromCompletedResidue_mk c i hi a).trans
    (nativeActualWireFromCompletedResidue_mk d j hj a).symm

#print axioms nativeActualWireArcCoeff_residue
#print axioms nativeActualWireArcRaw_residue
#print axioms nativeActualWireFromCompletedResidue_mk
#print axioms nativeActualWireFromCompletedResidue_same
end HigherReconstruction.D5ActualAffine
end
