import HigherReconstruction.DiagonalBRTVActualKoszulCohsConeColumns31

/-! The actual lower native cone projection is Cohs signed-linear of degree 1; use the checked negative epsilon on the shifted slot. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (f : A ⟶ B)

theorem actualKoszulCohsConeSourceOut_mem31 :
    actualKoszulCohsConeSourceOutRaw31 f ∈ actualKoszulCohsHom31 (nativeKoszulCone31 f) A 1 := by
  apply (actualKoszulCohsHom_mem31 (nativeKoszulCone31 f) A 1 _).mpr
  funext i
  apply LinearMap.ext
  intro x
  let d : (-1:ℤ)+1=1+(-1) := by decide
  let e : target (i+1) (-1) = target i (-1)+1 := by simp only [target_eq]; omega
  change castComponent A.base (congrArg (fun q : ℤ => target i q) d)
      (castComponent A.base (compDegree i (-1) 1)
        (degreeSign (P k I) 1 • castComponent A.base e (A.action.h (i+1) x.2))) =
    degreeSign (P k I) 1 • castComponent A.base (compDegree i 1 (-1)) (A.action.h (i+1) x.2)
  simp only [map_smul,castComponent_trans]
  let t : target i (-1)+1 = target i (1+(-1)) :=
    (compDegree i (-1) 1).trans (congrArg (fun q : ℤ => target i q) d)
  change degreeSign (P k I) 1 • castComponent A.base t (castComponent A.base e (A.action.h (i+1) x.2)) =
    degreeSign (P k I) 1 • castComponent A.base (compDegree i 1 (-1)) (A.action.h (i+1) x.2)
  exact congrArg (fun z : A.base.cochain.X (target i (1+(-1))) => degreeSign (P k I) 1 • z)
    (castComponent_trans A.base e t (A.action.h (i+1) x.2))

#print axioms actualKoszulCohsConeSourceOut_mem31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
