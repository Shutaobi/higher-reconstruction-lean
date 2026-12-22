import HigherReconstruction.DiagonalBRTVActualKoszulBoundedShift31
import HigherReconstruction.DiagonalBRTVActualKoszulGradedHom31

/-! The genuine old homogeneous identity out of the signed native shift commutes with epsilon with its own degree sign, so is an actual Cohs graded arrow. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem actualKoszulCohsShiftOut_mem31 (A : KoszulBounded31 F) (n : ℤ) :
    (nativeShiftOut31 A.base n) ∈ actualKoszulCohsHom31 (A.nativeKoszulShift31 n) A n := by
  apply (actualKoszulCohsHom_mem31 (A.nativeKoszulShift31 n) A n (nativeShiftOut31 A.base n)).mpr
  funext i
  apply LinearMap.ext
  intro x
  let d : (-1:ℤ)+n=n+(-1) := add_comm _ _
  let h : target (i+n) (-1) = target i (-1)+n := by simp only [target_eq]; omega
  change castComponent A.base (congrArg (fun p : ℤ => target i p) d)
      (castComponent A.base (compDegree i (-1) n)
        (castComponent A.base (target_eq (target i (-1)) n).symm
          (degreeSign (P k I) n • castComponent A.base h (A.action.h (i+n) x)))) =
    degreeSign (P k I) n • castComponent A.base (compDegree i n (-1))
      (A.action.h (target i n) (castComponent A.base (target_eq i n).symm x))
  simp only [map_smul,action_h_cast31,castComponent_trans]

#print axioms actualKoszulCohsShiftOut_mem31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
