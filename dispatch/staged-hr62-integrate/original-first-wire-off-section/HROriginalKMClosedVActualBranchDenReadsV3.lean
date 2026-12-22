import HROriginalKMClosedVOriginalAxisDenTable
import HROriginalKMClosedVActualReducedBranchReads
import HROriginalKMClosedVActualLongPairLocalization

/-! On the actual polynomial branch maps, every original closed
fibre chart denominator reads its exact polynomial, including
the sixth's true v⁶ cut. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface HROriginalKMOriginalFieldFibrePairs
open HROriginalKMSixChartActualPrincipalRings
open W4Universal UniversalResidual OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem closedVActualAnyDen_read (r : Fin 5) (b : Option (Fin 5)) :
    originalSixFieldPairFstDen K c i hi (residue c) (some r) b =
      closedVActualPolynomialRead K c i hi r
        (closedVPivotSpecialize K r (originalSixPairFstDen K (some r) b)) := by
  let E := closedVActualFibreEquiv K c i hi r
  have h : E (originalSixFieldPairFstDen K c i hi (residue c) (some r) b) = closedVHypersurfaceRead K r
      (closedVPivotSpecialize K r (originalSixPairFstDen K (some r) b)) :=
    closedVActualFibreEquiv_read K c i hi r _
  exact E.injective (h.trans (closedVActualPolynomialRead_equiv K c i hi r _).symm)

theorem closedVActualLeftBranch_den (j : Fin 4) (b : Option (Fin 5)) :
    closedVActualLeftBranch K c i hi j (originalSixFieldPairFstDen K c i hi (residue c) (some j.castSucc) b) =
      if b=some j.castSucc then 1 else if b=some j.succ then Polynomial.X else 0 := by
  rw [closedVActualAnyDen_read]
  have h := closedVActualBranchRead_poly K c i hi j.castSucc
    (closedVAxisRead K false 0) (closedVLeftAxis_kills K j)
    (closedVPivotSpecialize K j.castSucc (originalSixPairFstDen K (some j.castSucc) b))
  change closedVActualLeftBranch K c i hi j (closedVActualPolynomialRead K c i hi j.castSucc
    (closedVPivotSpecialize K j.castSucc (originalSixPairFstDen K (some j.castSucc) b))) = _ at h
  rw [h]
  cases b with
  | none => exact closedVAxis_sixthDen_zero K j.castSucc false
  | some s =>
    change closedVAxisRead K false 0 (closedVPivotSpecialize K j.castSucc
      (pivotSwitchDenominator K j.castSucc (slotBand j.castSucc s))) = _
    rw [closedVAxisOriginalDen_table]
    have hm : (j.castSucc = s) ↔ (some s = some j.castSucc) := by simp only [Option.some.injEq, eq_comm]
    have hn : (j.castSucc.val+1=s.val) ↔ (some s=some j.succ) := by
      constructor
      · intro h
        exact congrArg some (show j.succ = s from Fin.ext h).symm
      · intro h
        exact (congrArg Fin.val (Option.some.inj h)).symm
    change (if j.castSucc = s then 1 else if j.castSucc.val+1=s.val then Polynomial.X else 0) = _
    by_cases hA : j.castSucc=s
    · rw [if_pos hA, if_pos (hm.mp hA)]
    · rw [if_neg hA, if_neg (mt hm.mpr hA)]
      by_cases hB : j.castSucc.val+1=s.val
      · rw [if_pos hB, if_pos (hn.mp hB)]
      · rw [if_neg hB, if_neg (mt hn.mpr hB)]

theorem closedVActualRightBranch_den (j : Fin 4) (b : Option (Fin 5)) :
    closedVActualRightBranch K c i hi j (originalSixFieldPairFstDen K c i hi (residue c) (some j.succ) b) =
      if b=some j.succ then 1 else if b=some j.castSucc then Polynomial.X else 0 := by
  rw [closedVActualAnyDen_read]
  have h := closedVActualBranchRead_poly K c i hi j.succ
    (closedVAxisRead K true 0) (closedVRightAxis_kills K j)
    (closedVPivotSpecialize K j.succ (originalSixPairFstDen K (some j.succ) b))
  change closedVActualRightBranch K c i hi j (closedVActualPolynomialRead K c i hi j.succ
    (closedVPivotSpecialize K j.succ (originalSixPairFstDen K (some j.succ) b))) = _ at h
  rw [h]
  cases b with
  | none => exact closedVAxis_sixthDen_zero K j.succ true
  | some s =>
    change closedVAxisRead K true 0 (closedVPivotSpecialize K j.succ
      (pivotSwitchDenominator K j.succ (slotBand j.succ s))) = _
    rw [closedVAxisOriginalDen_table]
    have hm : (j.succ = s) ↔ (some s = some j.succ) := by simp only [Option.some.injEq, eq_comm]
    have hn : (s.val+1=j.succ.val) ↔ (some s=some j.castSucc) := by
      simp only [Option.some.injEq]
      constructor
      · intro h
        exact Fin.ext (by change s.val=j.val; change s.val+1=j.val+1 at h; omega)
      · rintro rfl
        rfl
    change (if j.succ = s then 1 else if s.val+1=j.succ.val then Polynomial.X else 0) = _
    by_cases hA : j.succ=s
    · rw [if_pos hA, if_pos (hm.mp hA)]
    · rw [if_neg hA, if_neg (mt hm.mpr hA)]
      by_cases hB : s.val+1=j.succ.val
      · rw [if_pos hB, if_pos (hn.mp hB)]
      · rw [if_neg hB, if_neg (mt hn.mpr hB)]

#print axioms closedVActualAnyDen_read
#print axioms closedVActualLeftBranch_den
#print axioms closedVActualRightBranch_den
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
