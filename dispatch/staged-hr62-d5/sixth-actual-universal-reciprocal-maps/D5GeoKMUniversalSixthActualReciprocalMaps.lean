import D5GeoKMUniversalSixthActualOldVDoubleOverlapBack

/-! The two actual reciprocal arrows on the whole original common
principal opens. Each arrow is lifted through the two named original
localizations and sends the marked reciprocal unit to its literal
inverse. The round-trip checks are separate leaves. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance vChartCommonRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance vChartCommonModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance vChartCommonAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (vChartCommonModule K).toDistribMulAction

theorem exactOldVDenseU_unit_U : IsUnit (exactOldVDenseU_U K) :=
  isUnit_of_mul_eq_one _ _ (exactOldVDenseU_UV K)

theorem exactOldVDenseU_unit_V : IsUnit (exactOldVDenseU_V K) :=
  isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (exactOldVDenseU_UV K))

theorem universalSixthCommon_unit_U : IsUnit (universalSixthVReciprocal K) :=
  isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (universalSixth_V_mul_reciprocal K))

theorem universalSixthCommon_unit_V : IsUnit (universalSixthBaseRead K (oldUV K)) :=
  isUnit_of_mul_eq_one _ _ (universalSixth_V_mul_reciprocal K)

private theorem exactOldUToVDenseU_Pu_unit :
    IsUnit (exactOldUToVDenseU K (oldUCoeff K (oldUPu K))) := by
  rw [exactOldUToVDenseU_C, exactOldUBaseToVDenseU_Pu]
  have hPv : IsUnit (exactOldVDenseUCartan K (vProduct K)) :=
    IsUnit.map (exactOldVDenseURead K) (IsLocalization.Away.algebraMap_isUnit
      (S := OldVDense K) (oldVProduct K))
  exact ((exactOldVDenseU_unit_V K).pow 5).mul hPv

def exactOldUPuToVDenseU : OldUPrincipal K →+* OldVDenseU K :=
  IsLocalization.Away.lift (S := OldUPrincipal K) (g := exactOldUToVDenseU K)
    (oldUCoeff K (oldUPu K)) (exactOldUToVDenseU_Pu_unit K)

theorem exactOldUPuToVDenseU_read (a : OldUChart K) :
    exactOldUPuToVDenseU K (oldUPrincipalRead K a) = exactOldUToVDenseU K a :=
  IsLocalization.Away.lift_eq (S := OldUPrincipal K) (g := exactOldUToVDenseU K)
    (oldUCoeff K (oldUPu K)) (exactOldUToVDenseU_Pu_unit K) a

private theorem exactOldUPuToVDenseU_V_unit :
    IsUnit (exactOldUPuToVDenseU K (oldUBaseToPu K (oldUV K))) := by
  change IsUnit (exactOldUPuToVDenseU K (oldUPrincipalRead K (oldUCoeff K (oldUV K))))
  rw [exactOldUPuToVDenseU_read, exactOldUToVDenseU_C, exactOldUBaseToVDenseU_V]
  exact exactOldVDenseU_unit_V K

def exactSixthVToOldVDenseU : OldUPrincipalV K →+* OldVDenseU K :=
  IsLocalization.Away.lift (S := OldUPrincipalV K) (g := exactOldUPuToVDenseU K)
    (oldUBaseToPu K (oldUV K)) (exactOldUPuToVDenseU_V_unit K)

theorem exactSixthVToOldVDenseU_read (a : OldUPrincipal K) :
    exactSixthVToOldVDenseU K (oldUPrincipalVRead K a) = exactOldUPuToVDenseU K a :=
  IsLocalization.Away.lift_eq (S := OldUPrincipalV K) (g := exactOldUPuToVDenseU K)
    (oldUBaseToPu K (oldUV K)) (exactOldUPuToVDenseU_V_unit K) a

theorem exactSixthVToOldVDenseU_chart (a : OldUChart K) :
    exactSixthVToOldVDenseU K (universalSixthChartRead K a) = exactOldUToVDenseU K a := by
  change exactSixthVToOldVDenseU K (oldUPrincipalVRead K (oldUPrincipalRead K a)) = _
  rw [exactSixthVToOldVDenseU_read, exactOldUPuToVDenseU_read]

theorem exactSixthVToOldVDenseU_base (a : OldUBase K) :
    exactSixthVToOldVDenseU K (universalSixthBaseRead K a) = exactOldUBaseToVDenseU K a := by
  change exactSixthVToOldVDenseU K (universalSixthChartRead K (oldUCoeff K a)) = _
  rw [exactSixthVToOldVDenseU_chart, exactOldUToVDenseU_C]

theorem exactSixthVToOldVDenseU_reciprocal :
    exactSixthVToOldVDenseU K (universalSixthVReciprocal K) = exactOldVDenseU_U K := by
  have ha := congrArg (exactSixthVToOldVDenseU K) (universalSixth_V_mul_reciprocal K)
  simp only [map_mul, map_one, exactSixthVToOldVDenseU_base, exactOldUBaseToVDenseU_V] at ha
  exact (exactOldVDenseU_unit_V K).mul_left_cancel
    (ha.trans ((mul_comm _ _).trans (exactOldVDenseU_UV K)).symm)

theorem universalOldVDenseToSixth_Cartan (a : Cartan K) :
    universalOldVDenseToSixth K (gCoeff K a) = universalOldVCartanToSixth K a := by
  change universalOldVDenseToSixth K (oldVOpen K (oldVCoeff K a)) = _
  rw [universalOldVDenseToSixth_read, universalOldVToSixth_C]

private theorem universalOldVDenseToSixth_U_unit :
    IsUnit (universalOldVDenseToSixth K (gCoeff K (MvPolynomial.X none))) := by
  rw [universalOldVDenseToSixth_Cartan, universalOldVCartanToSixth_U]
  exact universalSixthCommon_unit_U K

def exactOldVDenseUToSixthV : OldVDenseU K →+* OldUPrincipalV K :=
  IsLocalization.Away.lift (S := OldVDenseU K) (g := universalOldVDenseToSixth K)
    (gCoeff K (MvPolynomial.X none)) (universalOldVDenseToSixth_U_unit K)

theorem exactOldVDenseUToSixthV_read (a : OldVDense K) :
    exactOldVDenseUToSixthV K (exactOldVDenseURead K a) = universalOldVDenseToSixth K a :=
  IsLocalization.Away.lift_eq (S := OldVDenseU K) (g := universalOldVDenseToSixth K)
    (gCoeff K (MvPolynomial.X none)) (universalOldVDenseToSixth_U_unit K) a

theorem exactOldVDenseUToSixthV_Cartan (a : Cartan K) :
    exactOldVDenseUToSixthV K (exactOldVDenseUCartan K a) = universalOldVCartanToSixth K a := by
  change exactOldVDenseUToSixthV K (exactOldVDenseURead K (gCoeff K a)) = _
  rw [exactOldVDenseUToSixthV_read, universalOldVDenseToSixth_Cartan]

theorem exactOldVDenseUToSixthV_X :
    exactOldVDenseUToSixthV K (exactOldVDenseU_X K) = universalOldVXOnSixth K := by
  change exactOldVDenseUToSixthV K (exactOldVDenseURead K (oldVOpen K (oldVX K))) = _
  rw [exactOldVDenseUToSixthV_read, universalOldVDenseToSixth_read, universalOldVToSixth_X]

theorem exactOldVDenseUToSixthV_Y :
    exactOldVDenseUToSixthV K (exactOldVDenseU_Y K) = universalOldVYOnSixth K := by
  change exactOldVDenseUToSixthV K (exactOldVDenseURead K (oldVOpen K (oldVY K))) = _
  rw [exactOldVDenseUToSixthV_read, universalOldVDenseToSixth_read, universalOldVToSixth_Y]

theorem exactOldVDenseUToSixthV_U :
    exactOldVDenseUToSixthV K (exactOldVDenseU_U K) = universalSixthVReciprocal K := by
  rw [exactOldVDenseU_U, exactOldVDenseUToSixthV_Cartan, universalOldVCartanToSixth_U]

theorem exactOldVDenseUToSixthV_V :
    exactOldVDenseUToSixthV K (exactOldVDenseU_V K) = universalSixthBaseRead K (oldUV K) := by
  have ha := congrArg (exactOldVDenseUToSixthV K) (exactOldVDenseU_UV K)
  simp only [map_mul, map_one, exactOldVDenseUToSixthV_U] at ha
  exact (universalSixthCommon_unit_U K).mul_left_cancel
    (ha.trans ((mul_comm _ _).trans (universalSixth_V_mul_reciprocal K)).symm)

#print axioms exactSixthVToOldVDenseU_chart
#print axioms exactSixthVToOldVDenseU_base
#print axioms exactSixthVToOldVDenseU_reciprocal
#print axioms exactOldVDenseUToSixthV_read
#print axioms exactOldVDenseUToSixthV_Cartan
#print axioms exactOldVDenseUToSixthV_X
#print axioms exactOldVDenseUToSixthV_Y
#print axioms exactOldVDenseUToSixthV_U
#print axioms exactOldVDenseUToSixthV_V

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
