import D5ActualKMChainSimpleWallOriginalRawFactor
import D5ActualKMChainSimpleWallOriginalRatio

/-! The jth original factor on the jth adjacent wall uses its two
correct standard opens and literally reads X on both affine legs. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalRawFiveGenerators
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u

theorem actualKMChainSimpleWallRawFactor_mark (j : Fin 4) (right : Bool) :
    actualCanonicalVRawPivotMark (actualKMChainSimpleWallPivotIndex j right) (some j) = right := by
  cases right
  · change decide (j.castSucc < j.castSucc) = false
    simp
  · change decide (j.castSucc < j.succ) = true
    exact decide_eq_true (Fin.castSucc_lt_succ j)

variable (K : Type u) [Field K] [CharZero K]

theorem actualKMChainSimpleWallRawFactor_coordinate (j : Fin 4) (right : Bool) :
    nativeOrdinaryLinePolynomialRead (ActualKMChainSimpleWallBase K j)
      (actualKMChainSimpleWallPivotRead K j right
        (actualCanonicalVRawPivotSlot K (actualKMChainSimpleWallPivotIndex j right) (some j))) =
      lineX (ActualKMChainSimpleWallBase K j) := by
  let r := actualKMChainSimpleWallPivotIndex j right
  have hs : actualCanonicalVRawPivotSlot K r (some j) = projectiveValueAt K r j :=
    actualCanonicalVRawPivotRead_residual K r j
  have hv : actualKMChainSimpleWallPivotRead K j right
      (projectiveValueAt K (actualKMChainSimpleWallPivotIndex j right) j) = Polynomial.X := by
    cases right
    · exact actualKMChainSimpleWall_left_ratio K j
    · exact actualKMChainSimpleWall_right_ratio K j
  let q := nativeOrdinaryLinePolynomialRead (ActualKMChainSimpleWallBase K j)
  exact (congrArg (fun z : EAt K r => q (actualKMChainSimpleWallPivotRead K j right z)) hs).trans
    ((congrArg (fun z : Polynomial (ActualKMChainSimpleWallBase K j) => q z) hv).trans
      (nativeOrdinaryLinePolynomialRead_X _))

#print axioms actualKMChainSimpleWallRawFactor_mark
#print axioms actualKMChainSimpleWallRawFactor_coordinate
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
