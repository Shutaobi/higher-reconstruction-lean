import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictToHZero31

/-! Every closed degree-zero map of the actual projective Cohs table is an original strict K map, and its actual cohomology class has a strict representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

open DiagonalClasses (exacts)

theorem actualKoszulCohsHZero_strictCycleSurj31 {A B : actualKoszulFiniteProjectiveObj31 F} :
    Function.Surjective (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B)) := by
  intro z
  let D := actualCohsKLinearComplex31 A.val B.val
  have hz : D.d 0 z.val = 0 := z.property
  have hd := congrArg (fun u : D.X (0+1) => u.val) hz
  let zz : actualKoszulCohsClosedZero31 A.val B.val := ⟨z.val,hd⟩
  let E := actualKoszulCohsClosedZeroEquiv31 A.val B.val
  let f : A ⟶ B := E.symm zz
  refine ⟨f,Subtype.ext ?_⟩
  exact congrArg (fun u : actualKoszulCohsClosedZero31 A.val B.val => u.val) (E.apply_symm_apply zz)

theorem actualKoszulCohsHZero_strictClassSurj31 {A B : actualKoszulFiniteProjectiveObj31 F} :
    Function.Surjective (fun f : A ⟶ B => Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f)) :=
  (exacts ((actualKoszulFiniteProjectiveCohsTable31 F).hom A B) 0).mkQ_surjective.comp
    (actualKoszulCohsHZero_strictCycleSurj31 (A:=A) (B:=B))

#print axioms actualKoszulCohsHZero_strictCycleSurj31
#print axioms actualKoszulCohsHZero_strictClassSurj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
