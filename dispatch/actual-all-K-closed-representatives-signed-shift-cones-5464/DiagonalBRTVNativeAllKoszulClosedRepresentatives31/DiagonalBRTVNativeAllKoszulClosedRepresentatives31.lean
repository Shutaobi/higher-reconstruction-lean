import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryIngress31

/-! Read the true closed degree-zero native K-map on the same all-bounded
labels. Projectivity was not used in the underlying closed-map equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
open DiagonalClasses (exacts)

theorem nativeAllKoszulSourceStrictCycle_surj31 {A B : KoszulBounded31 F} :
    Function.Surjective (nativeAllKoszulSourceStrictCycle31 (A:=A) (B:=B)) := by
  intro z
  let D := actualCohsKLinearComplex31 A B
  have hz : D.d 0 z.val = 0 := z.property
  have hd := congrArg (fun u : D.X (0+1) => u.val) hz
  let zz : actualKoszulCohsClosedZero31 A B := ⟨z.val,hd⟩
  let E := actualKoszulCohsClosedZeroEquiv31 A B
  let f : A ⟶ B := E.symm zz
  refine ⟨f,Subtype.ext ?_⟩
  exact congrArg (fun u : actualKoszulCohsClosedZero31 A B => u.val) (E.apply_symm_apply zz)

theorem nativeAllKoszulSourceStrictClass_surj31 {A B : KoszulBounded31 F} :
    Function.Surjective (fun f : A ⟶ B => Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f)) :=
  (exacts ((actualKoszulCohsTable31 F).hom A B) 0).mkQ_surjective.comp
    (nativeAllKoszulSourceStrictCycle_surj31 (A:=A) (B:=B))

#print axioms nativeAllKoszulSourceStrictCycle_surj31
#print axioms nativeAllKoszulSourceStrictClass_surj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
