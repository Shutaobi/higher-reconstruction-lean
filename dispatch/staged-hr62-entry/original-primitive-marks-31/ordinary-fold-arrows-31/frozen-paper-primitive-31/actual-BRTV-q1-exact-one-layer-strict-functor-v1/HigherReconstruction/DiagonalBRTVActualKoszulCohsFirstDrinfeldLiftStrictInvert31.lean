import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictDirectMapRead31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftConeInvert31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroDerivedMaps31

/-! Invert the original strict denominator at the direct map field
and transfer back along the exact original functor equality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

variable {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B)

theorem actualKoszulCohsFirstDrinfeldLiftStrictDirectQuasiIsIso31
    (hf : actualKoszulCohsProjectiveQuasi31 F f) :
    IsIso ((actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q).map f) := by
  apply (Table.originalHZero_isIso_iff31 Q.dg _).mpr
  exact (actualKoszulCohsFirstDrinfeldLiftStrictDirectMapConeClass31 Q f).symm ▸
    actualKoszulCohsFirstDrinfeldLiftConeClassInvertible31 Q f hf

theorem actualKoszulCohsFirstDrinfeldLiftStrictQuasiIsIso31
    (hf : actualKoszulCohsProjectiveQuasi31 F f) :
    IsIso ((actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).map f) :=
  Table.strictRead_isIso_of_natIso31 (eqToIso (actualKoszulCohsFirstDrinfeldLiftStrictDirect_eq31 Q).symm) f
    (actualKoszulCohsFirstDrinfeldLiftStrictDirectQuasiIsIso31 Q f hf)

#print axioms actualKoszulCohsFirstDrinfeldLiftStrictDirectQuasiIsIso31
#print axioms actualKoszulCohsFirstDrinfeldLiftStrictQuasiIsIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
