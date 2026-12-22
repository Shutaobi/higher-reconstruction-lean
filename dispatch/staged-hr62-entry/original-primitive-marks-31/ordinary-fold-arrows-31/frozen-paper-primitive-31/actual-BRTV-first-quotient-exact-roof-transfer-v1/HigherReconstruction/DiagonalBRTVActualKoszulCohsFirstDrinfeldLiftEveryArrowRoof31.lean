import HigherReconstruction.DiagonalBRTVRoofEquationNatIso31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftProjectiveFac31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveOwnRoofAll31

/-! Every arrow between the actual Q₁ labels admits an original
projective strict roof. The witness equation is in Q₁ itself,
via the same strict ingress and its native comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

abbrev actualKoszulCohsFirstDrinfeldLiftStrictHZero31 :=
  actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q

theorem actualKoszulCohsFirstDrinfeldLiftEveryArrowRoof31 (a : Affine F)
    (h : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization (actualKoszulCohsHZeroQuasi31 F))
    {A B : actualKoszulFiniteProjectiveObj31 F}
    (f : (actualKoszulCohsFirstDrinfeldLiftStrictHZero31 Q).obj A ⟶
      (actualKoszulCohsFirstDrinfeldLiftStrictHZero31 Q).obj B) :
    ∃ (T : actualKoszulFiniteProjectiveObj31 F) (s : T ⟶ A) (g : T ⟶ B),
      actualKoszulCohsProjectiveQuasi31 F s ∧
        (actualKoszulCohsFirstDrinfeldLiftStrictHZero31 Q).map s ≫ f =
          (actualKoszulCohsFirstDrinfeldLiftStrictHZero31 Q).map g := by
  let q := actualKoszulCohsProjectiveQ31 F
  let E := actualKoszulCohsFirstDrinfeldLiftProjectiveEquiv31 Q h
  let e := actualKoszulCohsFirstDrinfeldLiftProjectiveFac31 Q h
  let y : (q ⋙ E.functor).obj A ⟶ (q ⋙ E.functor).obj B := (e.app A).hom ≫ f ≫ (e.app B).inv
  obtain ⟨v,hv⟩ := E.functor.map_surjective y
  obtain ⟨T,s,g,hs,_,hr⟩ := actualKoszulCohsProjective_everyArrow_roof31 a (A:=A) (B:=B) v
  have eh : (q ⋙ E.functor).map s ≫ y = (q ⋙ E.functor).map g := by
    change E.functor.map (q.map s) ≫ y = E.functor.map (q.map g)
    rw [← hv,← E.functor.map_comp,hr]
  exact ⟨T,s,g,hs,roofEquation_of_natIso31 e s g f eh⟩

#print axioms actualKoszulCohsFirstDrinfeldLiftEveryArrowRoof31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
