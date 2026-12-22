import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroQProjClass31

/-! The H⁰ category of the same native projective Cohs dg table really projects to Qproj, with both laws checked on arbitrary same-table strict representatives. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

def actualKoszulCohsHZeroToQProj31 (F : P k I) :
    Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F) ⥤ actualKoszulCohsProjectiveDerived31 F where
  obj A := (actualKoszulCohsProjectiveQ31 F).obj A.val
  map {A B} z := actualKoszulCohsHZeroQProjClass31 (A:=A.val) (B:=B.val) z
  map_id A := by
    change actualKoszulCohsHZeroQProjClass31 (A:=A.val) (B:=A.val)
      (Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A.val) (B:=A.val) (𝟙 A.val))) = _
    rw [actualKoszulCohsHZeroQProjClass_read31,Functor.map_id]
  map_comp {A B C} x y := by
    let T := actualKoszulFiniteProjectiveCohsTable31 F
    change actualKoszulCohsHZeroQProjClass31 (A:=A.val) (B:=C.val) (T.comp (zero_add (0:ℤ)) y x) =
      actualKoszulCohsHZeroQProjClass31 (A:=A.val) (B:=B.val) x ≫
      actualKoszulCohsHZeroQProjClass31 (A:=B.val) (B:=C.val) y
    obtain ⟨f,rfl⟩ := actualKoszulCohsHZero_strictClassSurj31 (A:=A.val) (B:=B.val) x
    obtain ⟨g,rfl⟩ := actualKoszulCohsHZero_strictClassSurj31 (A:=B.val) (B:=C.val) y
    rw [T.comp_cls,← actualKoszulCohsSourceStrictCycle_comp31 f g]
    rw [actualKoszulCohsHZeroQProjClass_read31,actualKoszulCohsHZeroQProjClass_read31,
      actualKoszulCohsHZeroQProjClass_read31,Functor.map_comp]

#print axioms actualKoszulCohsHZeroToQProj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
