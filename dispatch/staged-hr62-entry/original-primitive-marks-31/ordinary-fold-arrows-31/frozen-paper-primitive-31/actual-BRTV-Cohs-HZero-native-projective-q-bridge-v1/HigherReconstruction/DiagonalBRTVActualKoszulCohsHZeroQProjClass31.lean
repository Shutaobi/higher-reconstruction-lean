import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroStrictHomotopy31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroStrictRepresentatives31

/-! Maps from the exact cohomology classes of the native projective Cohs table into Qproj, independent of the chosen strict representative by the genuinely verified projective cylinder. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

def actualKoszulCohsHZeroQProjClass31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (z : (actualKoszulFiniteProjectiveCohsTable31 F).Hom A B 0) :
    (actualKoszulCohsProjectiveQ31 F).obj A ⟶ (actualKoszulCohsProjectiveQ31 F).obj B :=
  (actualKoszulCohsProjectiveQ31 F).map
    (Classical.choose (actualKoszulCohsHZero_strictClassSurj31 (A:=A) (B:=B) z))

theorem actualKoszulCohsHZeroQProjClass_read31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    actualKoszulCohsHZeroQProjClass31 (A:=A) (B:=B)
      (Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f)) =
    (actualKoszulCohsProjectiveQ31 F).map f :=
  actualKoszulCohsHZero_strictClassQEquality31 _ f
    (Classical.choose_spec (actualKoszulCohsHZero_strictClassSurj31 (A:=A) (B:=B)
      (Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f))))

#print axioms actualKoszulCohsHZeroQProjClass31
#print axioms actualKoszulCohsHZeroQProjClass_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
