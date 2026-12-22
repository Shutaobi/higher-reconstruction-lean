import D5GeoKMUniversalResidualRatioValues
import D5GeoKMW4ActualDenseFactorization

/-! The actual original residual ratios on the *same* old dense open D(P_v).
Uniform in the five pivots; no inverse of P_v or of y′ is introduced on the
whole chart or on the completed special fiber. The local ambient kernels
and their identification with the projective closure are separate. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
universe u
open W4Universal
variable (K : Type u) [Field K]

local instance residualOldVRing : CommRing (OldVChart K) :=
  Ideal.Quotient.commRing (oldVChartIdeal K)
local instance residualOldVModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance residualOldVAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (residualOldVModule K).toDistribMulAction

private theorem oldProductMulInv : gProd K * gInvProd K = 1 :=
  IsLocalization.Away.mul_invSelf (S := OldVDense K) (oldVProduct K)

private theorem oldProductFactors (r : Fin 5) :
    gProd K = gCoeff K (prefixAt K r) * gCoeff K (ell K r) * gCoeff K (suffixAt K r) := by
  change gCoeff K (vProduct K) = _
  rw [← map_mul, ← map_mul, pivot_cartan_full K r]

def oldInvSuffix (r : Fin 5) : OldVDense K :=
  (gCoeff K (prefixAt K r) * gCoeff K (ell K r)) * gInvProd K

theorem oldSuffixMulInv (r : Fin 5) : gCoeff K (suffixAt K r) * oldInvSuffix K r = 1 := by
  calc
    _ = gProd K * gInvProd K := by
      change gCoeff K (suffixAt K r) *
        ((gCoeff K (prefixAt K r) * gCoeff K (ell K r)) * gInvProd K) = _
      rw [oldProductFactors K r]
      ac_rfl
    _ = 1 := oldProductMulInv K

def oldDensePAt (r : Fin 5) : OldVDense K :=
  gCoeff K (ell K r) * gCoeff K (suffixAt K r) * gInvY K
def oldDenseQAt (r : Fin 5) : OldVDense K := gY K * oldInvSuffix K r

variable [CharZero K]

private theorem oldDensePQAt (r : Fin 5) :
    oldDensePAt K r * oldDenseQAt K r = gCoeff K (ell K r) := by
  calc
    _ = gCoeff K (ell K r) * (gCoeff K (suffixAt K r) * oldInvSuffix K r) *
        (gY K * gInvY K) := by
      change (gCoeff K (ell K r) * gCoeff K (suffixAt K r) * gInvY K) *
        (gY K * oldInvSuffix K r) = _
      ac_rfl
    _ = _ := by simp only [oldSuffixMulInv, universal_w4_old_dense_y_unit, mul_one]

private def oldDenseVar (r : Fin 5) : Bool → OldVDense K
  | false => oldDensePAt K r
  | true => oldDenseQAt K r
private def auxiliaryRaw (r : Fin 5) : PivotPoly K →+* OldVDense K :=
  MvPolynomial.eval₂Hom (gCoeff K) (oldDenseVar K r)
omit [CharZero K] in
private theorem auxiliaryRaw_C (r : Fin 5) (a : Cartan K) :
    auxiliaryRaw K r (MvPolynomial.C a) = gCoeff K a := by
  simp only [auxiliaryRaw, MvPolynomial.eval₂Hom_C]
omit [CharZero K] in
private theorem auxiliaryRaw_X (r : Fin 5) (j : Bool) :
    auxiliaryRaw K r (MvPolynomial.X j) = oldDenseVar K r j := by
  simp only [auxiliaryRaw, MvPolynomial.eval₂Hom_X']
private theorem auxiliaryRaw_kills (r : Fin 5) : pivotAtIdeal K r ≤ RingHom.ker (auxiliaryRaw K r) := by
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = MvPolynomial.X false * MvPolynomial.X true - MvPolynomial.C (ell K r) :=
    Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  simp only [(auxiliaryRaw K r).map_mul, (auxiliaryRaw K r).map_sub,
    auxiliaryRaw_C, auxiliaryRaw_X, oldDenseVar, oldDensePQAt, sub_self]

def residualDenseSigma (r : Fin 5) : EAt K r →+* OldVDense K :=
  Ideal.Quotient.lift (pivotAtIdeal K r) (auxiliaryRaw K r)
    (fun _ h => RingHom.mem_ker.mp (auxiliaryRaw_kills K r h))
theorem residualDenseSigma_C (r : Fin 5) (a : Cartan K) :
    residualDenseSigma K r (eAtCoeff K r a) = gCoeff K a := by
  simpa only [residualDenseSigma, eAtCoeff, RingHom.comp_apply, eAtMk, Ideal.Quotient.lift_mk]
    using auxiliaryRaw_C K r a
theorem residualDenseSigma_P (r : Fin 5) :
    residualDenseSigma K r (pAt K r) = oldDensePAt K r := by
  simpa only [residualDenseSigma, pAt, eAtMk, Ideal.Quotient.lift_mk, oldDenseVar]
    using auxiliaryRaw_X K r false
theorem residualDenseSigma_Q (r : Fin 5) :
    residualDenseSigma K r (qAt K r) = oldDenseQAt K r := by
  simpa only [residualDenseSigma, qAt, eAtMk, Ideal.Quotient.lift_mk, oldDenseVar]
    using auxiliaryRaw_X K r true

omit [CharZero K] in
private theorem oldXY : gX K * gY K = -(2 * gProd K) := by
  have h0 : oldVX K * oldVY K + oldVCoeff K (2 * vProduct K) = 0 := by
    change oldVMk K (MvPolynomial.X false) * oldVMk K (MvPolynomial.X true) +
      oldVMk K (MvPolynomial.C (2 * vProduct K)) = 0
    rw [← map_mul, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h := congrArg (oldVOpen K) h0
  rw [(oldVOpen K).map_add, (oldVOpen K).map_mul, (oldVOpen K).map_zero] at h
  change gX K * gY K + gCoeff K (2 * vProduct K) = 0 at h
  have h' : gX K * gY K + 2 * gProd K = 0 := by
    simpa only [map_mul, map_ofNat] using h
  calc
    _ = gX K * gY K + 2 * gProd K - 2 * gProd K := by ring
    _ = _ := by rw [h', zero_sub]

theorem residualDenseSigma_oldX (r : Fin 5) :
    residualDenseSigma K r (oldXAt K r) = gX K := by
  simp only [oldXAt, map_neg, map_mul, map_ofNat, residualDenseSigma_C, residualDenseSigma_P]
  calc
    _ = -(2 * gProd K) * gInvY K := by
      change -(2 * gCoeff K (prefixAt K r) *
        (gCoeff K (ell K r) * gCoeff K (suffixAt K r) * gInvY K)) = _
      rw [oldProductFactors K r]
      ring
    _ = (gX K * gY K) * gInvY K := by rw [oldXY K]
    _ = _ := by rw [mul_assoc, universal_w4_old_dense_y_unit K, mul_one]

theorem residualDenseSigma_oldY (r : Fin 5) :
    residualDenseSigma K r (oldYAt K r) = gY K := by
  simp only [oldYAt, map_mul, residualDenseSigma_Q, residualDenseSigma_C]
  change (gY K * oldInvSuffix K r) * gCoeff K (suffixAt K r) = _
  rw [mul_assoc, mul_comm (oldInvSuffix K r), oldSuffixMulInv K r, mul_one]

def originalDenseRatioAt (r : Fin 5) (j : Fin 4) : OldVDense K :=
  if j.castSucc < r then gCoeff K (suffixAt K j.castSucc) * gInvY K
  else gY K * oldInvSuffix K j.castSucc

omit [CharZero K] in
private theorem invSuffix_mul_rightInterval (j r : Fin 5) (h : ¬ j < r) :
    oldInvSuffix K r * gCoeff K (rightInterval K r j) = oldInvSuffix K j := by
  have hint : gCoeff K (rightInterval K r j) * gCoeff K (suffixAt K j) =
      gCoeff K (suffixAt K r) := by
    rw [← map_mul, pivot_cartan_tail_right K j r h]
  calc
    _ = (oldInvSuffix K r * gCoeff K (rightInterval K r j)) *
        (gCoeff K (suffixAt K j) * oldInvSuffix K j) := by
      rw [oldSuffixMulInv K j, mul_one]
    _ = (oldInvSuffix K r * gCoeff K (suffixAt K r)) * oldInvSuffix K j := by
      rw [← hint]
      ac_rfl
    _ = _ := by rw [mul_comm (oldInvSuffix K r), oldSuffixMulInv K r, one_mul]

theorem residualDenseSigma_oldRatio (r : Fin 5) (j : Fin 4) :
    residualDenseSigma K r (projectiveValueAt K r j) = originalDenseRatioAt K r j := by
  by_cases h : j.castSucc < r
  · simp only [projectiveValueAt, originalDenseRatioAt, if_pos h, map_mul,
      residualDenseSigma_P, residualDenseSigma_C]
    calc
      _ = (gCoeff K (ell K r) *
          (gCoeff K (strictBetween K j.castSucc r) * gCoeff K (suffixAt K r))) *
          gInvY K := by
        change (gCoeff K (ell K r) * gCoeff K (suffixAt K r) * gInvY K) *
          gCoeff K (strictBetween K j.castSucc r) = _
        ac_rfl
      _ = _ := by rw [← map_mul, ← map_mul, pivot_cartan_tail_left K j.castSucc r h]
  · simp only [projectiveValueAt, originalDenseRatioAt, if_neg h, map_mul,
      residualDenseSigma_Q, residualDenseSigma_C]
    change (gY K * oldInvSuffix K r) * gCoeff K (rightInterval K r j.castSucc) = _
    rw [mul_assoc, invSuffix_mul_rightInterval K j.castSucc r h]

#print axioms oldSuffixMulInv
#print axioms residualDenseSigma_C
#print axioms residualDenseSigma_P
#print axioms residualDenseSigma_Q
#print axioms residualDenseSigma_oldX
#print axioms residualDenseSigma_oldY
#print axioms residualDenseSigma_oldRatio

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
