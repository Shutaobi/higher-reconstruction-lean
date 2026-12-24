import HigherReconstruction.PaperJoins.Sec081ActualArcTzeroRootEvaluation
import HigherReconstruction.PaperJoins.Sec081ActualFivePivotRelativeResidueCoefficient
import D5GeoKMUniversalResidualOldMap
import D5GeoKMUniversalFirstActualOldBNonzero

/-! On each of the five genuine first-arc pivot polynomial charts,
set t=0, p=1/2, q=2, so U=1, X'=-1, Y'=2, Z=1 and G=0.
The same actual old B=X'-2G therefore reads -1. This is a witness
in the original affine-arc chart, not in the completed local
contracted closed fibre. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMPivotArcPolynomial
open GenericDoubleRoot Weyl Singular UniversalResidual W4Universal
open HROriginalKMOriginalArcChartCompletedRings HROriginalSecondChartOriginalSurface
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
variable (K : Type u) [Field K] [CharZero K] (c : K)

def actualPivotResidualTzeroRead81 (r : Fin 5) : EAt K r →+* K :=
  (actualPolynomialTzeroRead81 K (1/2) 2).comp (originalActualPivotOldRead81 K c r)

omit [CharZero K] in
private theorem actualPivotTzero_p81 (r : Fin 5) :
    actualPivotResidualTzeroRead81 K c r (pAt K r) = 1/2 := by
  change actualPolynomialTzeroRead81 K (1/2) 2 (originalActualPivotOldRead81 K c r (pAt K r)) = _
  rw [actualPivotReadP81,actualPolynomialTzeroRead_first81]

omit [CharZero K] in
private theorem actualPivotTzero_q81 (r : Fin 5) :
    actualPivotResidualTzeroRead81 K c r (qAt K r) = 2 := by
  change actualPolynomialTzeroRead81 K (1/2) 2 (originalActualPivotOldRead81 K c r (qAt K r)) = _
  rw [actualPivotReadQ81,actualPolynomialTzeroRead_second81]

omit [CharZero K] in
private theorem actualPivotTzero_root81 (r j : Fin 5) :
    actualPivotResidualTzeroRead81 K c r (eAtCoeff K r (MvPolynomial.X (some j))) = 0 := by
  change actualPolynomialTzeroRead81 K (1/2) 2
    (originalActualPivotOldRead81 K c r (eAtCoeff K r (MvPolynomial.X (some j)))) = 0
  rw [actualPivotReadRoot81,actualPolynomialTzeroRead_C81,originalActualParameterRootConstantZero81]

private theorem actualPivotTzero_U81 (r : Fin 5) :
    actualPivotResidualTzeroRead81 K c r (eAtCoeff K r (MvPolynomial.X none)) = 1 := by
  change actualPolynomialTzeroRead81 K (1/2) 2 (originalActualPivotRelativeU81 K c r) = 1
  rw [originalActualPivotRelativeU_read81,map_sub,map_mul,actualPolynomialTzeroRead_first81,
    actualPolynomialTzeroRead_second81,actualPolynomialTzeroRead_C81,originalActualParameterRootConstantZero81]
  norm_num

private theorem actualPivotTzero_ell81 (r j : Fin 5) :
    actualPivotResidualTzeroRead81 K c r (eAtCoeff K r (ell K j)) = 1 := by
  rw [ell,map_add,map_add,actualPivotTzero_U81,actualPivotTzero_root81,add_zero]

private theorem actualPivotTzero_prefix81 (r : Fin 5) :
    actualPivotResidualTzeroRead81 K c r (eAtCoeff K r (prefixAt K r)) = 1 := by
  let w : Fin 5 → W4Universal.Cartan K := fun j => if j < r then ell K j else 1
  have hw (j : Fin 5) : actualPivotResidualTzeroRead81 K c r (eAtCoeff K r (w j)) = 1 := by
    change actualPivotResidualTzeroRead81 K c r (eAtCoeff K r (if j < r then ell K j else 1)) = 1
    split_ifs
    · exact actualPivotTzero_ell81 K c r j
    · rw [map_one,map_one]
  have he : prefixAt K r = w 0 * w 1 * w 2 * w 3 * w 4 := rfl
  rw [he]
  simp only [map_mul,hw,mul_one]

private theorem actualPivotTzero_suffix81 (r : Fin 5) :
    actualPivotResidualTzeroRead81 K c r (eAtCoeff K r (suffixAt K r)) = 1 := by
  let w : Fin 5 → W4Universal.Cartan K := fun j => if r < j then ell K j else 1
  have hw (j : Fin 5) : actualPivotResidualTzeroRead81 K c r (eAtCoeff K r (w j)) = 1 := by
    change actualPivotResidualTzeroRead81 K c r (eAtCoeff K r (if r < j then ell K j else 1)) = 1
    split_ifs
    · exact actualPivotTzero_ell81 K c r j
    · rw [map_one,map_one]
  have he : suffixAt K r = w 0 * w 1 * w 2 * w 3 * w 4 := rfl
  rw [he]
  simp only [map_mul,hw,mul_one]

def actualPivotOldVTzeroRead81 (r : Fin 5) : OldVChart K →+* K :=
  (actualPivotResidualTzeroRead81 K c r).comp (oldToResidual K r)

private theorem actualPivotOldVTzero_U81 (r : Fin 5) :
    actualPivotOldVTzeroRead81 K c r (originalOldVU K) = 1 := by
  change actualPivotResidualTzeroRead81 K c r (oldToResidual K r (oldVCoeff K (MvPolynomial.X none))) = 1
  rw [oldToResidual_C,actualPivotTzero_U81]

private theorem actualPivotOldVTzero_X81 (r : Fin 5) :
    actualPivotOldVTzeroRead81 K c r (oldVX K) = -1 := by
  change actualPivotResidualTzeroRead81 K c r (oldToResidual K r (oldVX K)) = -1
  rw [oldToResidual_X,oldXAt,map_neg,map_mul,map_mul,map_ofNat,actualPivotTzero_prefix81,actualPivotTzero_p81]
  norm_num

private theorem actualPivotOldVTzero_Y81 (r : Fin 5) :
    actualPivotOldVTzeroRead81 K c r (oldVY K) = 2 := by
  change actualPivotResidualTzeroRead81 K c r (oldToResidual K r (oldVY K)) = 2
  rw [oldToResidual_Y,oldYAt,map_mul,actualPivotTzero_q81,actualPivotTzero_suffix81,mul_one]

private theorem actualPivotOldVTzero_Z81 (r : Fin 5) :
    actualPivotOldVTzeroRead81 K c r (originalOldVZ K) = 1 := by
  rw [originalOldVZ,map_sub,map_pow,actualPivotOldVTzero_Y81,actualPivotOldVTzero_U81]
  ring

omit [CharZero K] in
private theorem actualPivotOldVTzero_paramRoot81 (r j : Fin 5) :
    actualPivotOldVTzeroRead81 K c r (originalOldVParamRead K (oldURoot K j)) = 0 := by
  have he : originalOldVParamRead K (oldURoot K j) = oldVCoeff K (MvPolynomial.X (some j)) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [he]
  change actualPivotResidualTzeroRead81 K c r (oldToResidual K r (oldVCoeff K (MvPolynomial.X (some j)))) = 0
  rw [oldToResidual_C,actualPivotTzero_root81]

omit [CharZero K] in
private theorem actualPivotOldVTzero_sigma81 (r : Fin 5) (n : ℕ) (h : 0 < n) :
    actualPivotOldVTzeroRead81 K c r (originalOldVParamRead K (oldUSigma K n)) = 0 :=
  actualOldUSigmaReadZeroFromOwnRoots81 K
    ((actualPivotOldVTzeroRead81 K c r).comp (originalOldVParamRead K))
    (actualPivotOldVTzero_paramRoot81 K c r) n h

private theorem actualPivotOldVTzero_G81 (r : Fin 5) :
    actualPivotOldVTzeroRead81 K c r (originalOldVG K) = 0 := by
  simp only [originalOldVG,map_sub,map_add,map_mul,map_pow,
    actualPivotOldVTzero_U81,actualPivotOldVTzero_Z81,
    actualPivotOldVTzero_sigma81 K c r 1 (by decide),
    actualPivotOldVTzero_sigma81 K c r 2 (by decide),
    actualPivotOldVTzero_sigma81 K c r 3 (by decide)]
  ring

theorem originalActualPivotOldVTzeroB81 (r : Fin 5) :
    actualPivotOldVTzeroRead81 K c r (originalOldVB K) = -1 := by
  rw [originalOldVB,map_sub,map_mul,map_ofNat,actualPivotOldVTzero_X81,actualPivotOldVTzero_G81,mul_zero,sub_zero]

private theorem actualNonzeroOfOwnEquivImage81 (R S : Type u) [CommRing R] [CommRing S]
    (e : R ≃+* S) (x : R) (h : e x ≠ 0) : x ≠ 0 := by
  intro hx
  rw [hx,map_zero] at h
  exact h rfl

local instance actualPivotTzeroFirstArcRing81 (r : Fin 5) :
    CommRing (firstArcTensor c (originalPivotSurfaceScalar K r)) :=
  firstArcTensor_commRing c (originalPivotSurfaceScalar K r)

theorem originalActualPivotFirstArcB_ne_zero81 (r : Fin 5) :
    chartToFirstArcTensor c (originalPivotSurfaceScalar K r) (oldToResidual K r (originalOldVB K)) ≠ 0 := by
  apply @actualNonzeroOfOwnEquivImage81 (firstArcTensor c (originalPivotSurfaceScalar K r))
    (OriginalArcSmoothPolynomial K) (firstArcTensor_commRing c (originalPivotSurfaceScalar K r))
    inferInstance (originalArcPivotPolynomialEquiv K c r)
    (chartToFirstArcTensor c (originalPivotSurfaceScalar K r) (oldToResidual K r (originalOldVB K)))
  rw [← originalActualPivotOldRead_eqOwnArc81]
  intro h
  have he := originalActualPivotOldVTzeroB81 K c r
  change actualPolynomialTzeroRead81 K (1/2) 2
    (originalActualPivotOldRead81 K c r (oldToResidual K r (originalOldVB K))) = -1 at he
  rw [h,map_zero] at he
  exact (by norm_num : (0 : K) ≠ -1) he

#print axioms originalActualPivotOldVTzeroB81
#print axioms originalActualPivotFirstArcB_ne_zero81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMPivotArcPolynomial
end
