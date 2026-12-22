import D5ActualKMSpinPlusWallStandardIntersection
import D5ActualKMSpinPlusWallUSixthAffineCover
import D5ActualTwoOpenInverseToLiteralGluing

/-! The discarded part of the positive standard chart is really covered
by the reciprocal negative chart. Verify an actual scheme open cover. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K]

theorem actualKMSpinPlusWallStandard_covers (z : ActualKMSpinPlusWallStandardLine K) :
    ∃ (b : Bool) (y : side (ActualKMSpinPlusUHalf K) (ActualKMSpinPlusVHalf K) b),
      (actualTwoOpenLeg (actualKMSpinPlusWallStandardLeft K) (actualKMSpinPlusWallStandardRight K) b).base y = z := by
  let B := ActualKMSpinPlusWallBase K
  obtain ⟨b, y, hy⟩ := nativeOrdinaryReciprocalLine_covers B z
  cases b with
  | false =>
    rcases actualKMSpinPlusWallUSixthAffine_cover K y with hU | hD
    · have h : y ∈ Set.range (nativeOrdinaryLinePositiveSpec B).base := by
        change y ∈ Set.range (exactPrincipalSpec (Polynomial.X : Polynomial B)).base
        rw [exactPrincipalSpec_range]
        exact hU
      obtain ⟨t, ht⟩ := h
      refine ⟨true, (nativeOrdinaryLineInverseSpec B).base t, ?_⟩
      change (nativeOrdinaryReciprocalLineIncl B true).base ((nativeOrdinaryLineInverseSpec B).base t) = z
      calc
        _ = (nativeOrdinaryLineInverseSpec B ≫ nativeOrdinaryReciprocalLineIncl B true).base t := by
          rw [Scheme.comp_base_apply]
          rfl
        _ = (nativeOrdinaryLinePositiveSpec B ≫ nativeOrdinaryReciprocalLineIncl B false).base t :=
          congrArg (fun f : _ ⟶ NativeOrdinaryReciprocalLine B => f.base t)
            (nativeOrdinaryReciprocalLine_isPullback B).w.symm
        _ = z := by
          rw [Scheme.comp_base_apply, ht]
          exact hy
    · have h : y ∈ Set.range (exactPrincipalSpec (actualKMSpinPlusWallUSixthDenom K)).base := by
        rw [exactPrincipalSpec_range]
        exact hD
      obtain ⟨t, ht⟩ := h
      refine ⟨false, t, ?_⟩
      change (exactPrincipalSpec (actualKMSpinPlusWallUSixthDenom K) ≫
        nativeOrdinaryReciprocalLineIncl B false).base t = z
      rw [Scheme.comp_base_apply, ht]
      exact hy
  | true =>
    exact ⟨true, y, hy⟩

#print axioms actualKMSpinPlusWallStandard_covers
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
