import HigherReconstruction.DiagonalBRTVNativeRightHullConeDisplay31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondHullPerfectDenom31

/-! Consume the literal module cone comparison on the same native
Q₁ and the exact existing W₂ display predicate. No h₂ assumption. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u h
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable {CH : Type h} [CategoryTheory.Category CH]
variable (i : Table.OriginalHZeroObj31 Q₁.dg ⥤ CH)
variable (cone : CategoryTheory.Arrow CH → CH)
variable (rho : CH ⥤ Table.NativeRightHZero31 Q₁.dg) [rho.Full] [rho.Faithful]

omit [Fintype I] in
theorem actualKoszulCohsSecondHullDisplay_from_rightModuleRead31
    (hSingleton : Table.LiteralHullRightSingletonRead31 i rho)
    (hCone : Table.LiteralHullRightConeRead31 i cone rho) :
    ActualKoszulCohsDrinfeldHullConeDisplays31 Q₁ i cone :=
  fun {_ _ _} f h => Table.nativeRightHullConeDisplay31 i cone rho hSingleton hCone f h

#print axioms actualKoszulCohsSecondHullDisplay_from_rightModuleRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
