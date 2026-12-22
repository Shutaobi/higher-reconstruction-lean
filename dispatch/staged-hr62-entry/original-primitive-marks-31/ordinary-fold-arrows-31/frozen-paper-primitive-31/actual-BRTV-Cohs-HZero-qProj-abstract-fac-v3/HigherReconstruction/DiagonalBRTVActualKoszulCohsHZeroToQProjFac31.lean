import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroToQProj31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroStrictReadFacade31

/-! Original strict qProj and the true projective Cohs H⁰ projection
agree naturally on precisely the same ordinary source. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k]

def actualKoszulCohsHZeroToQProj_fac31 (F : P k I) :
    actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsHZeroToQProj31 F ≅ actualKoszulCohsProjectiveQ31 F := by
  unfold actualKoszulCohsStrictToHZero31 actualKoszulCohsHZeroToQProj31
  exact Table.originalHZeroFunctorOfStrictRead_fac31 (actualKoszulFiniteProjectiveCohsTable31 F)
    (actualKoszulCohsProjectiveQ31 F)
    (fun {A B} f => actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f)
    (fun _ => rfl)
    (fun {_ _ _} f g => actualKoszulCohsSourceStrictCycle_comp31 f g)
    (fun A B => actualKoszulCohsHZero_strictClassSurj31 (A:=A) (B:=B))
    (fun {A B} z => actualKoszulCohsHZeroQProjClass31 (A:=A) (B:=B) z)
    (fun {A B} f => actualKoszulCohsHZeroQProjClass_read31 (A:=A) (B:=B) f)

#print axioms actualKoszulCohsHZeroToQProj_fac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
