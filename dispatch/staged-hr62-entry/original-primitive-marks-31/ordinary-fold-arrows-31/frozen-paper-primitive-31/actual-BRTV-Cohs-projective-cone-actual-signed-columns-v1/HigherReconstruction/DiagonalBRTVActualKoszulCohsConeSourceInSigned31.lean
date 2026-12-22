import HigherReconstruction.DiagonalBRTVActualKoszulCohsConeColumns31

/-! The actual lower native cone column in degree −1 obeys the precise anticommutation law; both native epsilon signs agree on the same transported coordinates. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (f : A ⟶ B)

theorem actualKoszulCohsConeSourceIn_mem31 :
    actualKoszulCohsConeSourceInRaw31 f ∈ actualKoszulCohsHom31 A (nativeKoszulCone31 f) (-1) := by
  apply (actualKoszulCohsHom_mem31 A (nativeKoszulCone31 f) (-1) _).mpr
  rw [actualRegrade_self31]
  funext i
  apply LinearMap.ext
  intro x
  let h (j : ℤ) : j=target j (-1)+1 := by simp only [target_eq]; omega
  let e : target (target i (-1)+1) (-1) = target (target i (-1)) (-1)+1 := by
    simp only [target_eq]
    omega
  let D := (nativeKoszulCone31 f).base
  let c := compDegree i (-1) (-1)
  change castComponent D c (0,castComponent A.base (h (target i (-1))) (A.action.h i x)) =
    degreeSign (P k I) (-1) • castComponent D c
      (B.action.h (target i (-1)) 0,degreeSign (P k I) 1 • castComponent A.base e
        (A.action.h (target i (-1)+1) (castComponent A.base (h i) x)))
  rw [← map_smul]
  apply congrArg (castComponent D c)
  apply Prod.ext
  · change (0 : B.base.cochain.X (target (target i (-1)) (-1))) =
      degreeSign (P k I) (-1) • B.action.h (target i (-1)) 0
    rw [map_zero,smul_zero]
  · have hs : degreeSign (P k I) (-1) * degreeSign (P k I) 1 = 1 := by simp [degreeSign]
    change castComponent A.base (h (target i (-1))) (A.action.h i x) =
      degreeSign (P k I) (-1) • (degreeSign (P k I) 1 • castComponent A.base e
        (A.action.h (target i (-1)+1) (castComponent A.base (h i) x)))
    simp only [action_h_cast31,castComponent_trans,smul_smul,hs,one_smul]

#print axioms actualKoszulCohsConeSourceIn_mem31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
