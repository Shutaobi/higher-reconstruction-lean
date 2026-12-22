import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondRepresentedPerfectDenom31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldIngressInverts31

/-! Direct W₂ inversion by the actual second epsilon, with the
existence of its original perfect cone fully attached. Not the
universal localization property of the second free quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)

theorem actualKoszulCohsSecondDrinfeldIngressInverts31 :
    (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁).IsInvertedBy
      (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂) := by
  apply actualKoszulCohsSecondDrinfeldIngressInverts_of_RepresentedPerfectCone31 s Q₁ a h₁ Q₂
  intro A B f hf
  let x := (show (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg) ⟶ ⟨B⟩ from f)
  let e := actualKoszulCohsSecondDrinfeldNativeW_eq_representedPerfect31 s Q₁ a h₁
  exact Eq.mp (congrArg (fun W : MorphismProperty (Table.OriginalHZeroObj31 Q₁.dg) => W x) e) hf

#print axioms actualKoszulCohsSecondDrinfeldIngressInverts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
