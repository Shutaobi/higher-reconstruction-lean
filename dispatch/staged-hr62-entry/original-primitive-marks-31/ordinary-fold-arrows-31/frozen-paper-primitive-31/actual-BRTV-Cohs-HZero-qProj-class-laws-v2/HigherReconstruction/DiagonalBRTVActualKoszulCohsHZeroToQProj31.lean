import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroQProjClassLaws31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroFunctorOfClassMaps31

/-! The true native H⁰ projection into the exact projective localization uses checked class multiplication and identity with no approximation of its Hom spaces. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

def actualKoszulCohsHZeroToQProj31 (F : P k I) :
    Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F) ⥤ actualKoszulCohsProjectiveDerived31 F :=
  Table.originalHZeroFunctorOfClassMaps31 (actualKoszulFiniteProjectiveCohsTable31 F)
    ((actualKoszulCohsProjectiveQ31 F).obj)
    (fun {_ _} z => actualKoszulCohsHZeroQProjClass31 z)
    (actualKoszulCohsHZeroQProjClass_one31)
    (fun {_ _ _} x y => actualKoszulCohsHZeroQProjClass_mul31 x y)

#print axioms actualKoszulCohsHZeroToQProj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
