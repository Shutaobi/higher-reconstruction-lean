import HigherReconstruction.DiagonalBRTVActualKoszulBoundedShift31
import HigherReconstruction.DiagonalBRTVActualKoszulGradedHom31

/-! The genuine homogeneous identity into the signed native shift is an actual Cohs arrow. Both epsilon signs multiply to one on the same degree carrier. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

private theorem actualKoszulShiftSignInv31 (n : ℤ) :
    degreeSign (P k I) (-n) * degreeSign (P k I) n = 1 := by
  by_cases hn : n % 2 = 0
  · have hneg : (-n) % 2 = 0 := by omega
    simp [degreeSign,hn,hneg]
  · have hneg : (-n) % 2 ≠ 0 := by omega
    simp [degreeSign,hn,hneg]

theorem actualKoszulCohsShiftIn_mem31 (A : KoszulBounded31 F) (n : ℤ) :
    nativeShiftIn31 A.base n ∈ actualKoszulCohsHom31 A (A.nativeKoszulShift31 n) (-n) := by
  apply (actualKoszulCohsHom_mem31 A (A.nativeKoszulShift31 n) (-n) (nativeShiftIn31 A.base n)).mpr
  funext i
  apply LinearMap.ext
  intro x
  let d : (-1:ℤ)+(-n)=(-n)+(-1) := add_comm _ _
  let h (j : ℤ) : j=target j (-n)+n := by simp only [target_eq]; omega
  let e : target (target i (-n)+n) (-1) = target (target i (-n)) (-1)+n := by
    simp only [target_eq]
    omega
  change castComponent (nativeShift31 A.base n) (congrArg (fun p : ℤ => target i p) d)
      (castComponent (nativeShift31 A.base n) (compDegree i (-1) (-n))
        (castComponent A.base (h (target i (-1))) (A.action.h i x))) =
    degreeSign (P k I) (-n) • castComponent (nativeShift31 A.base n) (compDegree i (-n) (-1))
      (degreeSign (P k I) n • castComponent A.base e
        (A.action.h (target i (-n)+n) (castComponent A.base (h i) x)))
  simp only [nativeShift31_cast,map_smul,action_h_cast31,castComponent_trans,smul_smul,
    actualKoszulShiftSignInv31,one_smul]

#print axioms actualKoszulCohsShiftIn_mem31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
