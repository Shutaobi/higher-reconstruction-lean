import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveComparisonFull31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveComparisonFaithful31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveObjectCover31

/-! The same q31 comparison is an ordinary equivalence, assembled
only from the exact original strict projective roof clauses. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

theorem actualKoszulCohsProjectiveComparison_isEquivalence31 (a : Affine F) :
    (actualKoszulCohsProjectiveComparison31 F).IsEquivalence where
  faithful := ⟨fun h => actualKoszulCohsProjectiveComparison_faithful31 a _ _ h⟩
  full := ⟨fun x => actualKoszulCohsProjectiveComparison_full31 a x⟩
  essSurj := ⟨actualKoszulCohsProjectiveComparison_essSurj31 a⟩

def actualKoszulCohsProjectiveComparisonEquiv31 (a : Affine F) :
    actualKoszulCohsProjectiveDerived31 F ≌ derived31 F :=
  letI := actualKoszulCohsProjectiveComparison_isEquivalence31 a
  (actualKoszulCohsProjectiveComparison31 F).asEquivalence

#print axioms actualKoszulCohsProjectiveComparison_isEquivalence31
#print axioms actualKoszulCohsProjectiveComparisonEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
