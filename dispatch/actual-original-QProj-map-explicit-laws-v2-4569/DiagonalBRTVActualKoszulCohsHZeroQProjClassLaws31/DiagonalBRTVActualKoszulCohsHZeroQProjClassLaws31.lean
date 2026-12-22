import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroQProjClass31

/-! Functor laws of the genuine H⁰-to-Qproj class map, computed on real strict representatives with no dependent category-wrapper reduction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem actualKoszulCohsHZeroQProjClass_one31 (A : actualKoszulFiniteProjectiveObj31 F) :
    actualKoszulCohsHZeroQProjClass31 (A:=A) (B:=A) ((actualKoszulFiniteProjectiveCohsTable31 F).ident A) =
      𝟙 ((actualKoszulCohsProjectiveQ31 F).obj A) := by
  change actualKoszulCohsHZeroQProjClass31 (A:=A) (B:=A)
    (Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=A) (𝟙 A))) = _
  exact (actualKoszulCohsHZeroQProjClass_read31 (A:=A) (B:=A) (𝟙 A)).trans
    ((actualKoszulCohsProjectiveQ31 F).map_id A)

theorem actualKoszulCohsHZeroQProjClass_mul31 {A B C : actualKoszulFiniteProjectiveObj31 F}
    (x : (actualKoszulFiniteProjectiveCohsTable31 F).Hom A B 0)
    (y : (actualKoszulFiniteProjectiveCohsTable31 F).Hom B C 0) :
    actualKoszulCohsHZeroQProjClass31 (A:=A) (B:=C)
        ((actualKoszulFiniteProjectiveCohsTable31 F).comp (zero_add (0:ℤ)) y x) =
      actualKoszulCohsHZeroQProjClass31 (A:=A) (B:=B) x ≫
        actualKoszulCohsHZeroQProjClass31 (A:=B) (B:=C) y := by
  obtain ⟨f,rfl⟩ := actualKoszulCohsHZero_strictClassSurj31 (A:=A) (B:=B) x
  obtain ⟨g,rfl⟩ := actualKoszulCohsHZero_strictClassSurj31 (A:=B) (B:=C) y
  let T := actualKoszulFiniteProjectiveCohsTable31 F
  let Q := actualKoszulCohsProjectiveQ31 F
  let x := actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f
  let y := actualCohsFoldSourceStrictCycle31 (A:=B) (B:=C) g
  have h : T.comp (zero_add (0:ℤ)) (Table.degreeZero y) (Table.degreeZero x) =
      Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=C) (f ≫ g)) :=
    (T.comp_cls (zero_add (0:ℤ)) y x).trans
      (congrArg Table.degreeZero (actualKoszulCohsSourceStrictCycle_comp31 f g)).symm
  exact (congrArg (actualKoszulCohsHZeroQProjClass31 (A:=A) (B:=C)) h).trans
    ((actualKoszulCohsHZeroQProjClass_read31 (A:=A) (B:=C) (f ≫ g)).trans
      ((Q.map_comp f g).trans
        (congrArg₂ (fun a b => a ≫ b)
          (actualKoszulCohsHZeroQProjClass_read31 (A:=A) (B:=B) f)
          (actualKoszulCohsHZeroQProjClass_read31 (A:=B) (B:=C) g)).symm))

#print axioms actualKoszulCohsHZeroQProjClass_one31
#print axioms actualKoszulCohsHZeroQProjClass_mul31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
