import HigherReconstruction.PaperJoins.Sec081ActualArcTzeroRootEvaluation
import HigherReconstruction.PaperJoins.Sec081ActualSixthRelativeResidueHUnit

/-! A concrete witness on the genuine sixth *first arc* chart,
before completing the contraction target: specialize t=0, V=0,
Z=1. The same localized denominator PuH evaluates to one and the
actual old A evaluates to -2. This is not an evaluation on the
closed fibre over the contracted point. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
open GenericDoubleRoot Weyl Singular
open HROriginalSecondChartOriginalSurface HROriginalKMOriginalCartanBase HROriginalKMSixthPuHPolynomial
open HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1100000
variable (K : Type u) [Field K] (c : K)

local instance actualSixthOldCartanEval81 : Algebra (OriginalSixthBase K) (OldUBase K) :=
  (oldUSixthBScalar K).toAlgebra
local instance actualSixthOldLocEval81 : CommRing (OldSixthPuHPolynomialRing K) :=
  inferInstanceAs (CommRing (Localization.Away (oldSixthPuHDenominator K)))
local instance actualSixthArcLocEval81 : CommRing (OriginalSixthArcPolynomialOpen K c) :=
  inferInstanceAs (CommRing (Localization.Away (originalSixthArcPuH K c)))

def actualSixthBaseTzeroRead81 : OldUBase K →+* K :=
  (actualPolynomialTzeroRead81 K 0 1).comp ((originalSixthArcSpecialize K c).comp
    (oldUBase_polynomial_over_originalB K).toRingEquiv.toRingHom)

private theorem actualSixthBaseTzero_V81 : actualSixthBaseTzeroRead81 K c (oldUV K) = 0 := by
  change actualPolynomialTzeroRead81 K 0 1
    (MvPolynomial.map (parameter c) (oldUBase_polynomial_over_originalB K (oldUV K))) = 0
  rw [actualSixthOldRead_V81,MvPolynomial.map_X,actualPolynomialTzeroRead_first81]

private theorem actualSixthBaseTzero_Z81 : actualSixthBaseTzeroRead81 K c (oldUZ K) = 1 := by
  change actualPolynomialTzeroRead81 K 0 1
    (MvPolynomial.map (parameter c) (oldUBase_polynomial_over_originalB K (oldUZ K))) = 1
  rw [actualSixthOldRead_Z81,MvPolynomial.map_X,actualPolynomialTzeroRead_second81]

private theorem actualSixthBaseTzero_root81 (j : Fin 5) :
    actualSixthBaseTzeroRead81 K c (oldURoot K j) = 0 := by
  have h := (oldUBase_polynomial_over_originalB K).commutes (MvPolynomial.X j : OriginalSixthBase K)
  change oldUBase_polynomial_over_originalB K (MvPolynomial.rename OldUParam.root (MvPolynomial.X j)) =
    MvPolynomial.C (MvPolynomial.X j) at h
  rw [MvPolynomial.rename_X] at h
  change actualPolynomialTzeroRead81 K 0 1
    (MvPolynomial.map (parameter c) (oldUBase_polynomial_over_originalB K (MvPolynomial.X (OldUParam.root j)))) = 0
  rw [h,MvPolynomial.map_C,actualPolynomialTzeroRead_C81,originalActualParameterRootConstantZero81]

private theorem actualSixthBaseTzero_H81 : actualSixthBaseTzeroRead81 K c (oldUH K) = 1 := by
  rw [oldUH,map_add,map_one,map_mul,map_pow,actualSixthBaseTzero_V81]
  ring

private theorem actualSixthBaseTzero_P81 : actualSixthBaseTzeroRead81 K c (oldUP K) = 1 := by
  have hs := actualOldUSigmaReadZeroFromOwnRoots81 K (actualSixthBaseTzeroRead81 K c) (actualSixthBaseTzero_root81 K c)
  simp only [oldUP,map_add,map_sub,map_mul,map_pow,actualSixthBaseTzero_Z81,
    hs 2 (by decide),hs 4 (by decide)]
  ring

private theorem actualSixthBaseTzero_Pu81 : actualSixthBaseTzeroRead81 K c (oldUPu K) = 1 := by
  rw [oldUPu,map_prod]
  apply Finset.prod_eq_one
  intro j _
  rw [oldULambda,map_add,map_one,map_mul,actualSixthBaseTzero_V81,mul_zero,add_zero]

theorem originalActualSixthArcDenominatorTzero81 :
    actualPolynomialTzeroRead81 K 0 1 (originalSixthArcPuH K c) = 1 := by
  change actualSixthBaseTzeroRead81 K c (oldUPu K * oldUH K) = 1
  rw [map_mul,actualSixthBaseTzero_Pu81,actualSixthBaseTzero_H81,mul_one]

def actualSixthLocalizedTzeroRead81 : OriginalSixthArcPolynomialOpen K c →+* K :=
  IsLocalization.Away.lift (S := OriginalSixthArcPolynomialOpen K c)
    (g := actualPolynomialTzeroRead81 K 0 1) (originalSixthArcPuH K c)
    (by rw [originalActualSixthArcDenominatorTzero81]; exact isUnit_one)

private theorem actualSixthLocalizedTzeroRead_poly81 (z : OriginalSixthArcPolynomial K) :
    actualSixthLocalizedTzeroRead81 K c
      (algebraMap (OriginalSixthArcPolynomial K) (OriginalSixthArcPolynomialOpen K c) z) =
      actualPolynomialTzeroRead81 K 0 1 z := by
  exact IsLocalization.Away.lift_eq (S := OriginalSixthArcPolynomialOpen K c)
    (g := actualPolynomialTzeroRead81 K 0 1) (originalSixthArcPuH K c)
    (by rw [originalActualSixthArcDenominatorTzero81]; exact isUnit_one) z

variable [CharZero K]

def actualSixthOldTzeroRead81 : OldUPrincipal K →+* K :=
  (actualSixthLocalizedTzeroRead81 K c).comp ((originalSixthArcOldRead K c).comp
    (oldSixthPuHPolynomialEquiv K).toRingHom)

private theorem actualSixthOldTzeroRead_base81 (a : OldUBase K) :
    actualSixthOldTzeroRead81 K c (oldUBaseToPu K a) = actualSixthBaseTzeroRead81 K c a := by
  change actualSixthLocalizedTzeroRead81 K c (originalSixthArcOldRead K c
    (oldSixthPuHLocalizationEquiv K (oldUPuEliminationEquiv K (oldUBaseToPu K a)))) = _
  rw [oldUPuElimination_read,oldSixthPuHLocalizationEquiv_read]
  have h := localizeAlong_read (originalSixthArcSpecialize K c) (oldSixthPuHDenominator K)
      (oldUBase_polynomial_over_originalB K a)
  have he := congrArg (actualSixthLocalizedTzeroRead81 K c) h
  refine he.trans ?_
  exact actualSixthLocalizedTzeroRead_poly81 K c _

theorem originalActualSixthOldTzeroA81 :
    actualSixthOldTzeroRead81 K c (oldUPrincipalRead K (oldUA K)) = -(2 : K) := by
  let E := actualSixthOldTzeroRead81 K c
  let q := E.comp ((oldUPrincipalRead K).comp (Ideal.Quotient.mk (oldUIdeal K)))
  have hz : q (oldURelation K) = 0 := by
    change E (oldUPrincipalRead K (Ideal.Quotient.mk (oldUIdeal K) (oldURelation K))) = 0
    have hq : Ideal.Quotient.mk (oldUIdeal K) (oldURelation K) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change oldURelation K ∈ Ideal.span {oldURelation K}
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [hq,map_zero,map_zero]
  rw [oldURelation,map_add,map_mul] at hz
  change E (oldUPrincipalRead K (oldUA K)) * E (oldUBaseToPu K (oldUH K)) +
    E (oldUBaseToPu K (2 * (oldUP K + oldUV K * oldUQ K))) = 0 at hz
  have hB : actualSixthBaseTzeroRead81 K c (2 * (oldUP K + oldUV K * oldUQ K)) = 2 := by
    rw [map_mul,map_ofNat,map_add,map_mul,actualSixthBaseTzero_P81,actualSixthBaseTzero_V81,zero_mul,add_zero,mul_one]
  change actualSixthOldTzeroRead81 K c (oldUPrincipalRead K (oldUA K)) *
      actualSixthOldTzeroRead81 K c (oldUBaseToPu K (oldUH K)) +
      actualSixthOldTzeroRead81 K c (oldUBaseToPu K (2 * (oldUP K + oldUV K * oldUQ K))) = 0 at hz
  rw [actualSixthOldTzeroRead_base81,actualSixthOldTzeroRead_base81,
    actualSixthBaseTzero_H81,hB,mul_one] at hz
  calc
    _ = actualSixthOldTzeroRead81 K c (oldUPrincipalRead K (oldUA K)) + 2 - 2 := by ring
    _ = -(2 : K) := by rw [hz]; ring

local instance actualSixthArcRingEval81 : CommRing (firstArcTensor c (originalSixthSurfaceScalar K)) :=
  firstArcTensor_commRing c (originalSixthSurfaceScalar K)

private theorem actualNonzeroFromEquivRead81 (R S L : Type u) [CommRing R] [CommRing S] [CommRing L]
    (e : R ≃+* S) (f : S →+* L) (x : R) (h : f (e x) ≠ 0) : x ≠ 0 := by
  intro hx
  rw [hx,map_zero,map_zero] at h
  exact h rfl

theorem originalActualSixthArcA_ne_zero81 :
    chartToFirstArcTensor c (originalSixthSurfaceScalar K) (oldUPrincipalRead K (oldUA K)) ≠ 0 := by
  apply @actualNonzeroFromEquivRead81 (firstArcTensor c (originalSixthSurfaceScalar K))
    (OriginalSixthArcPolynomialOpen K c) K
    (firstArcTensor_commRing c (originalSixthSurfaceScalar K))
    (actualSixthArcLocEval81 K c) inferInstance (originalArcSixthPolynomialEquiv K c)
    (actualSixthLocalizedTzeroRead81 K c)
    (chartToFirstArcTensor c (originalSixthSurfaceScalar K) (oldUPrincipalRead K (oldUA K)))
  rw [originalArcSixthPolynomialEquiv_old]
  change actualSixthOldTzeroRead81 K c (oldUPrincipalRead K (oldUA K)) ≠ 0
  rw [originalActualSixthOldTzeroA81]
  exact neg_ne_zero.mpr (by norm_num)

#print axioms originalActualSixthArcDenominatorTzero81
#print axioms originalActualSixthOldTzeroA81
#print axioms originalActualSixthArcA_ne_zero81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
end
