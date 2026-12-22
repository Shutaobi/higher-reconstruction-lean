import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDerivedWCriterion31

/-! The full subcategory picked for the second free quotient is exactly
the inverse image of the original R-perfect objects under the same
Q₁ ordinary functor. Not merely a family of enough perfect labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
set_option maxRecDepth 4300

def actualKoszulCohsFirstDrinfeldNativeLabelIso31 (A : actualKoszulFiniteProjectiveObj31 F) :
    (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁).functor.obj
        (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg) ≅ (q31 F).obj A.val := by
  let Z := actualKoszulCohsStrictToHZero31 F
  let J := actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁
  let E := actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁
  let h := Functor.associator Z J E.functor ≪≫
    Functor.isoWhiskerLeft Z (actualKoszulCohsFirstDrinfeldLiftIngressNativeFac31 Q₁ a h₁) ≪≫
    actualKoszulCohsHZeroToNativeStrictFac31 F
  exact h.app A

theorem actualKoszulCohsSecondDrinfeldPerfectLabel_iff31 (A : actualKoszulFiniteProjectiveObj31 F) :
    nativeKoszulPerfectProjectiveLabel31 s A ↔
      FirstDerivedPerfect31 ((actualKoszulCohsFirstDrinfeldToREquiv31 s Q₁ a h₁).functor.obj
        (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg)) := by
  let N := nativeKoszulFirstDerivedEquivAffine31 s a
  let E := actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁
  let Y := E.functor.obj (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg)
  let j := actualKoszulCohsFirstDrinfeldNativeLabelIso31 (s:=s) Q₁ a h₁ A
  change (∃ X : FirstDerived R, FirstDerivedPerfect31 X ∧
      Nonempty (N.functor.obj X ≅ (q31 F).obj A.val)) ↔ FirstDerivedPerfect31 (N.inverse.obj Y)
  constructor
  · rintro ⟨X,hX,⟨e⟩⟩
    exact (firstDerivedPerfect31_iff_of_iso (N.unitIso.app X ≪≫ N.inverse.mapIso (e ≪≫ j.symm))).mp hX
  · intro hX
    exact ⟨N.inverse.obj Y, hX, ⟨N.counitIso.app Y ≪≫ j⟩⟩

#print axioms actualKoszulCohsFirstDrinfeldNativeLabelIso31
#print axioms actualKoszulCohsSecondDrinfeldPerfectLabel_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
