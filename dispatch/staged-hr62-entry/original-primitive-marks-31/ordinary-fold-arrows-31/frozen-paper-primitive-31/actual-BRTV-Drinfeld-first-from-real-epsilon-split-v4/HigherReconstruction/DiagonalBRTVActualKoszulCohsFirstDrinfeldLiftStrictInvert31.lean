import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftConeInvert31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictMapRead31

/-! Glue the already typed native cone inversion and the actual
same-arrow H⁰ readback, without heavy native cone reductions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B)

theorem actualKoszulCohsFirstDrinfeldLiftStrictQuasiInvertible31
    (hf : actualKoszulCohsProjectiveQuasi31 F f) :
    Q.dg.Invertible (show Q.dg.Hom A B 0 from
      (actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).map f) := by
  rw [actualKoszulCohsFirstDrinfeldLiftStrictMapConeClass31 Q f]
  exact actualKoszulCohsFirstDrinfeldLiftConeClassInvertible31 Q f hf

theorem actualKoszulCohsFirstDrinfeldLiftStrictQuasiIsIso31
    (hf : actualKoszulCohsProjectiveQuasi31 F f) :
    IsIso ((actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).map f) :=
  (Table.originalHZero_isIso_iff31 Q.dg _).mpr (actualKoszulCohsFirstDrinfeldLiftStrictQuasiInvertible31 Q f hf)

#print axioms actualKoszulCohsFirstDrinfeldLiftStrictQuasiInvertible31
#print axioms actualKoszulCohsFirstDrinfeldLiftStrictQuasiIsIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
