import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictDirect31

/-! Transport the already verified same-arrow roof along the
equality of the original strict ingress functors. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v w t
variable {C : Type u} [CategoryTheory.Category.{v} C] {D : Type w} [CategoryTheory.Category.{t} D]

theorem strictRoof_of_functorEq31 {W : MorphismProperty C} {P R : C ⥤ D} (e : P = R)
    (h : ∀ {A B : C} (x : P.obj A ⟶ P.obj B), StrictRoofAt31 W P x)
    {A B : C} (x : R.obj A ⟶ R.obj B) : StrictRoofAt31 W R x := by
  cases e
  exact h x

#print axioms strictRoof_of_functorEq31
end HigherReconstruction.PointRecovery.Morita
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

variable [Fintype I]

theorem actualKoszulCohsFirstDrinfeldLiftDirectEveryArrowRoof31 (a : Affine F)
    (h : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization (actualKoszulCohsHZeroQuasi31 F))
    {A B : actualKoszulFiniteProjectiveObj31 F}
    (f : (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q).obj A ⟶
      (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q).obj B) :
    StrictRoofAt31 (actualKoszulCohsProjectiveQuasi31 F) (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q) f :=
  strictRoof_of_functorEq31 (actualKoszulCohsFirstDrinfeldLiftStrictDirect_eq31 Q)
    (fun {U V} x => actualKoszulCohsFirstDrinfeldLiftEveryArrowRoof31 Q a h (A:=U) (B:=V) x) f

#print axioms actualKoszulCohsFirstDrinfeldLiftDirectEveryArrowRoof31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
