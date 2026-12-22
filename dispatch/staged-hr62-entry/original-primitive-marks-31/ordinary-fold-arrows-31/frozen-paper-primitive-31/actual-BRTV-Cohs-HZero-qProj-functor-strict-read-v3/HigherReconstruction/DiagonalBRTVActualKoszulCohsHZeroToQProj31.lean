import HigherReconstruction.DiagonalBRTVOriginalTableHZeroFunctorOfStrictRead31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroQProjClass31

/-! The genuine Cohs H⁰-to-projective-localization functor: all checks
on actual strict representatives are used via the abstract constructor,
with no new equality test on the large dependent arrow carriers. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k]

def actualKoszulCohsHZeroToQProj31 (F : P k I) :
    Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F) ⥤ actualKoszulCohsProjectiveDerived31 F :=
  Table.originalHZeroFunctorOfStrictRead31 (actualKoszulFiniteProjectiveCohsTable31 F)
    (actualKoszulCohsProjectiveQ31 F)
    (fun {A B} f => actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f)
    (fun _ => rfl)
    (fun {_ _ _} f g => actualKoszulCohsSourceStrictCycle_comp31 f g)
    (fun A B => actualKoszulCohsHZero_strictClassSurj31 (A:=A) (B:=B))
    (fun {A B} z => actualKoszulCohsHZeroQProjClass31 (A:=A) (B:=B) z)
    (fun {A B} f => actualKoszulCohsHZeroQProjClass_read31 (A:=A) (B:=B) f)

#print axioms actualKoszulCohsHZeroToQProj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
