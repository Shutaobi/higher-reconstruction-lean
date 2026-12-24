import HROriginalKMOriginalArcPivotPolynomialReads
import D5GeoKMUniversalResidualRatioValues
import HigherReconstruction.PaperJoins.Sec081ActualRelativePolynomialFirstJet
import Mathlib.Tactic.Ring

/-! The pulled-back relative residue on all FIVE original actual
pivot charts. Read the same old residual Y' and U into the genuine
smooth arc polynomial ring (p,q). Their Jacobian minor is exactly
Y', not a unit guessed from an independently chosen chart. Thus
dU∧dY'/Y'=dp∧dq on the common dense open, with the right side regular
and generating on the entire genuine polynomial chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMPivotArcPolynomial
open GenericDoubleRoot Weyl Singular UniversalResidual W4Universal
open HROriginalKMOriginalArcChartCompletedRings HROriginalSecondChartOriginalSurface
open MvPolynomial HigherReconstruction.RelativeJets81
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1100000
variable (K : Type u) [Field K]

local instance actualRelativeOldPivotCartan81 (r : Fin 5) : Algebra (OriginalResidualBase K) (EAt K r) :=
  (originalResidualBScalar K r).toAlgebra

variable (c : K)

/-- Same native first-arc polynomial equivalence and own original chart arrow. -/
def originalActualPivotOldRead81 (r : Fin 5) : EAt K r →+* OriginalArcSmoothPolynomial K :=
  (MvPolynomial.map (parameter c)).comp (originalResidualPolynomialEquiv K r).toRingEquiv.toRingHom

theorem originalActualPivotOldRead_eqOwnArc81 (r : Fin 5) (z : EAt K r) :
    originalActualPivotOldRead81 K c r z =
      originalArcPivotPolynomialEquiv K c r
        (chartToFirstArcTensor c (originalPivotSurfaceScalar K r) z) :=
  (originalArcPivotPolynomialEquiv_old K c r z).symm

def originalActualPivotRelativeU81 (r : Fin 5) : OriginalArcSmoothPolynomial K :=
  originalActualPivotOldRead81 K c r (eAtCoeff K r (MvPolynomial.X none))

def originalActualPivotRelativeYPrime81 (r : Fin 5) : OriginalArcSmoothPolynomial K :=
  originalActualPivotOldRead81 K c r (oldYAt K r)

theorem actualPivotReadRoot81 (r j : Fin 5) :
    originalActualPivotOldRead81 K c r (eAtCoeff K r (MvPolynomial.X (some j))) =
      MvPolynomial.C ((parameter c) (MvPolynomial.X j)) := by
  have h := (originalResidualPolynomialEquiv K r).commutes
    (MvPolynomial.X j : OriginalResidualBase K)
  change originalResidualPolynomialEquiv K r
      (eAtCoeff K r (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j))) =
    MvPolynomial.C (MvPolynomial.X j) at h
  rw [MvPolynomial.rename_X] at h
  change MvPolynomial.map (parameter c)
    (originalResidualPolynomialEquiv K r (eAtCoeff K r (MvPolynomial.X (some j)))) = _
  rw [h, MvPolynomial.map_C]

theorem actualPivotReadP81 (r : Fin 5) :
    originalActualPivotOldRead81 K c r (pAt K r) = (MvPolynomial.X false) :=
  (originalActualPivotOldRead_eqOwnArc81 K c r (pAt K r)).trans
    (originalArcPivotPolynomialEquiv_reads_PQ K c r false)

theorem actualPivotReadQ81 (r : Fin 5) :
    originalActualPivotOldRead81 K c r (qAt K r) = (MvPolynomial.X true) :=
  (originalActualPivotOldRead_eqOwnArc81 K c r (qAt K r)).trans
    (originalArcPivotPolynomialEquiv_reads_PQ K c r true)

theorem originalActualPivotRelativeU_read81 (r : Fin 5) :
    originalActualPivotRelativeU81 K c r =
      MvPolynomial.X false * MvPolynomial.X true -
        MvPolynomial.C ((parameter c) (MvPolynomial.X r)) := by
  have h := congrArg (originalActualPivotOldRead81 K c r) (universal_residual_pq K r)
  rw [map_mul, actualPivotReadP81, actualPivotReadQ81, ell, map_add, map_add,
    actualPivotReadRoot81] at h
  exact eq_sub_of_add_eq h.symm

def actualRelativeMinor81 (f g : OriginalArcSmoothPolynomial K) : OriginalArcSmoothPolynomial K :=
  partial81 false f * partial81 true g -
    partial81 true f * partial81 false g

private theorem relativeMinor_mul81 (f g h : OriginalArcSmoothPolynomial K) :
    actualRelativeMinor81 K f (g*h) =
      actualRelativeMinor81 K f g*h + g*actualRelativeMinor81 K f h := by
  simp only [actualRelativeMinor81, partial_mul]
  ring

private theorem relativeMinor_add81 (f g h : OriginalArcSmoothPolynomial K) :
    actualRelativeMinor81 K f (g+h) =
      actualRelativeMinor81 K f g + actualRelativeMinor81 K f h := by
  simp only [actualRelativeMinor81, map_add]
  ring

private theorem relativeMinor_self81 (f : OriginalArcSmoothPolynomial K) :
    actualRelativeMinor81 K f f = 0 := by
  unfold actualRelativeMinor81
  ring

private theorem relativeMinor_C81 (f : OriginalArcSmoothPolynomial K) (b : Base K) :
    actualRelativeMinor81 K f (MvPolynomial.C b) = 0 := by
  simp [actualRelativeMinor81, partial_C]

theorem actualPivotReadEll81 (r j : Fin 5) :
    originalActualPivotOldRead81 K c r (eAtCoeff K r (ell K j)) =
      originalActualPivotRelativeU81 K c r + MvPolynomial.C ((parameter c) (MvPolynomial.X j)) := by
  rw [ell,map_add,map_add,actualPivotReadRoot81]
  rfl

private theorem actualPivotSuffixMinor81 (r : Fin 5) :
    actualRelativeMinor81 K (originalActualPivotRelativeU81 K c r)
      (originalActualPivotOldRead81 K c r (eAtCoeff K r (suffixAt K r))) = 0 := by
  let U := originalActualPivotRelativeU81 K c r
  let w : Fin 5 → W4Universal.Cartan K := fun j => if r < j then ell K j else 1
  have hw (j : Fin 5) :
      actualRelativeMinor81 K U (originalActualPivotOldRead81 K c r (eAtCoeff K r (w j))) = 0 := by
    change actualRelativeMinor81 K U
      (originalActualPivotOldRead81 K c r (eAtCoeff K r (if r < j then ell K j else 1))) = 0
    split_ifs
    · rw [actualPivotReadEll81, relativeMinor_add81, relativeMinor_self81, relativeMinor_C81, add_zero]
    · rw [map_one,map_one]
      simp [actualRelativeMinor81, partial_one]
  have he : suffixAt K r = w 0 * w 1 * w 2 * w 3 * w 4 := rfl
  change actualRelativeMinor81 K U _ = 0
  rw [he]
  simp only [map_mul,relativeMinor_mul81,hw,zero_mul,mul_zero,add_zero]

private theorem actualPivotQMinor81 (r : Fin 5) :
    actualRelativeMinor81 K (originalActualPivotRelativeU81 K c r)
      (originalActualPivotOldRead81 K c r (qAt K r)) =
      originalActualPivotOldRead81 K c r (qAt K r) := by
  rw [actualPivotReadQ81,originalActualPivotRelativeU_read81]
  simp only [actualRelativeMinor81, map_sub, partial_C,
    partial_mul, partial_X_self,
    partial_X_of_ne (by decide : true ≠ false),
    partial_X_of_ne (by decide : false ≠ true)]
  ring

theorem originalActualFivePivotRelativeResidueCoefficient81 (r : Fin 5) :
    actualRelativeMinor81 K (originalActualPivotRelativeU81 K c r)
      (originalActualPivotRelativeYPrime81 K c r) =
      originalActualPivotRelativeYPrime81 K c r := by
  unfold originalActualPivotRelativeYPrime81 oldYAt
  rw [map_mul,relativeMinor_mul81,actualPivotQMinor81,
    actualPivotSuffixMinor81,mul_zero,add_zero]

private theorem actualPivotEll_ne_zero81 (r j : Fin 5) :
    originalActualPivotOldRead81 K c r (eAtCoeff K r (ell K j)) ≠ 0 := by
  intro h
  rw [actualPivotReadEll81, originalActualPivotRelativeU_read81] at h
  have h' := congrArg (partial81 false) h
  have hn : (MvPolynomial.X true : OriginalArcSmoothPolynomial K) = 0 := by
    simpa only [map_add,map_sub,map_zero,partial_C,
      partial_mul,partial_X_self,
      partial_X_of_ne (by decide : true ≠ false),
      one_mul,mul_zero,add_zero,sub_zero] using h'
  exact MvPolynomial.X_ne_zero _ hn

theorem originalActualPivotYPrime_ne_zero81 (r : Fin 5) :
    originalActualPivotRelativeYPrime81 K c r ≠ 0 := by
  let w : Fin 5 → W4Universal.Cartan K := fun j => if r < j then ell K j else 1
  have hw (j : Fin 5) :
      originalActualPivotOldRead81 K c r (eAtCoeff K r (w j)) ≠ 0 := by
    change originalActualPivotOldRead81 K c r
      (eAtCoeff K r (if r < j then ell K j else 1)) ≠ 0
    split_ifs
    · exact actualPivotEll_ne_zero81 K c r j
    · simp
  have he : suffixAt K r = w 0 * w 1 * w 2 * w 3 * w 4 := rfl
  unfold originalActualPivotRelativeYPrime81 oldYAt
  rw [he]
  simp only [map_mul,actualPivotReadQ81]
  exact mul_ne_zero (MvPolynomial.X_ne_zero _)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 2)) (hw 3)) (hw 4))

#print axioms originalActualPivotOldRead_eqOwnArc81
#print axioms actualPivotReadRoot81
#print axioms actualPivotReadP81
#print axioms actualPivotReadQ81
#print axioms actualPivotReadEll81
#print axioms originalActualPivotRelativeU_read81
#print axioms originalActualFivePivotRelativeResidueCoefficient81
#print axioms originalActualPivotYPrime_ne_zero81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMPivotArcPolynomial
end
