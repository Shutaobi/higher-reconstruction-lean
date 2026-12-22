import HigherReconstruction.DiagonalBRTVStrictRoofThroughEquivalence31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftProjectiveFac31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveOwnRoofAll31

/-! Same original projective roofs in Q₁, after the abstract
transport has already handled every object wrapper. -/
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
    StrictRoofAt31 (actualKoszulCohsProjectiveQuasi31 F) (actualKoszulCohsFirstDrinfeldLiftStrictHZero31 Q) f := by
  refine strictRoof_of_equivalence31 (actualKoszulCohsFirstDrinfeldLiftProjectiveEquiv31 Q h)
    (actualKoszulCohsFirstDrinfeldLiftProjectiveFac31 Q h) ?_ f
  intro U V x
  obtain ⟨T,s,g,hs,_,e⟩ := actualKoszulCohsProjective_everyArrow_roof31 a (A:=U) (B:=V) x
  exact ⟨T,s,g,hs,e⟩

#print axioms actualKoszulCohsFirstDrinfeldLiftEveryArrowRoof31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
