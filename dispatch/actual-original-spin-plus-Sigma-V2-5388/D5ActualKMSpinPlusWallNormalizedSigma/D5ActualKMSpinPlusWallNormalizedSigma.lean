import D5ActualKMSpinPlusWallVNormalizedZ
import D5ActualKMSymmetricSpinPairPolynomial

/-! Exact Cartan elementary coefficients on the actual r=2 affine
piece over the spin-plus wall, read in the genuine old V-coordinate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual Polynomial
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusB (j : Fin 5) : ActualKMSpinPlusWallBase K :=
  actualKMSpinPlusWallRead K (MvPolynomial.X j)
def actualKMSpinPlusWallVBaseRead : OldUBase K →+* Polynomial (ActualKMSpinPlusWallBase K) :=
  (actualKMSpinPlusWallVNormalizedRead K).comp Polynomial.C

theorem actualKMSpinPlusWallVBaseRead_root (j : Fin 5) :
    actualKMSpinPlusWallVBaseRead K (oldURoot K j) = C (actualKMSpinPlusB K j) :=
  (congrArg (fun x : EAt K 2 => actualKMSpinPlusWallPivotRead K x)
    (firstVOriginalNormalizedPivotRead_root K 2 j)).trans
    ((actualKMSpinPlusWallPivotRead_coeff K (MvPolynomial.X (some j))).trans
      (actualKMSpinPlusWallCoeff_X K (some j)))

theorem actualKMSpinPlusWallVBaseRead_V :
    actualKMSpinPlusWallVBaseRead K (oldUV K) = X :=
  actualKMSpinPlusWallVNormalizedRead_ratio K

theorem actualKMSpinPlusWallVBaseRead_Z :
    actualKMSpinPlusWallVBaseRead K (oldUZ K) = -C ((actualKMSpinPlusB K 3)^2) :=
  actualKMSpinPlusWallVNormalizedRead_Z K

def actualKMSpinPlusSigma (n : ℕ) : ActualKMSpinPlusWallBase K :=
  ∑ J ∈ (Finset.univ : Finset (Fin 5)).powersetCard n, ∏ j ∈ J, actualKMSpinPlusB K j

theorem actualKMSpinPlusWallVBaseRead_sigma (n : ℕ) :
    actualKMSpinPlusWallVBaseRead K (oldUSigma K n) = C (actualKMSpinPlusSigma K n) :=
  originalKMSigma_read_literal_constants K _ _ (actualKMSpinPlusWallVBaseRead_root K) n

theorem actualKMSpinPlusSigma_reads :
    let a := actualKMSpinPlusB K 0
    let b := actualKMSpinPlusB K 1
    let c := actualKMSpinPlusB K 2
    let d := actualKMSpinPlusB K 3
    let s := actualKMSpinPlusSigma K
    s 1 = a+b+c ∧ s 2 = a*b+a*c+b*c-d^2 ∧ s 3 = a*b*c-d^2*(a+b+c) ∧
      s 4 = -(d^2*(a*b+a*c+b*c)) ∧ s 5 = -(d^2*(a*b*c)) := by
  let F := actualKMSpinPlusWallVBaseRead K
  let B := actualKMSpinPlusB K
  let S := actualKMSpinPlusSigma K
  have hp : F (firstVParamProduct K) =
      (X + C (B 0)) * (X + C (B 1)) * (X + C (B 2)) * (X + C (B 3)) * (X + C (B 4)) := by
    rw [firstVParamProduct, map_prod, Fin.prod_univ_five]
    simp only [map_add, F, actualKMSpinPlusWallVBaseRead_V, actualKMSpinPlusWallVBaseRead_root, B, mul_assoc]
    ring
  have hc : F (firstVParamProduct K) = actualKMFiveCoefficientPolynomial S := by
    rw [firstVParamProduct_sum]
    simp only [F, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      pow_zero, pow_one, mul_one, actualKMFiveCoefficientPolynomial, S]
    simp only [map_add, map_mul, map_pow, actualKMSpinPlusWallVBaseRead_V, actualKMSpinPlusWallVBaseRead_sigma]
  have h4 : B 4 = -(B 3) := actualKMSpinPlusWall_opposite K
  have hl : actualKMFiveCoefficientPolynomial S =
      (X + C (B 0)) * (X + C (B 1)) * (X + C (B 2)) * (X + C (B 3)) * (X + C (-(B 3))) :=
    hc.symm.trans (hp.trans (congrArg (fun a : ActualKMSpinPlusWallBase K =>
      (X + C (B 0)) * (X + C (B 1)) * (X + C (B 2)) * (X + C (B 3)) * (X + C a)) h4))
  exact actualKMFiveOppositePair_coefficients S _ _ _ _ hl

#print axioms actualKMSpinPlusWallVBaseRead_root
#print axioms actualKMSpinPlusWallVBaseRead_V
#print axioms actualKMSpinPlusWallVBaseRead_Z
#print axioms actualKMSpinPlusWallVBaseRead_sigma
#print axioms actualKMSpinPlusSigma_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
