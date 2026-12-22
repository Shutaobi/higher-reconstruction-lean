import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondRepresentedPerfectDenom31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondPerfectFullCones31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondPerfectFullShifts31

/-! Apply Drinfeld §3.4 to the exact same sized §3.1 free quotient,
where the Hom complexes are over the field k. The ambient and
marked perfect full subcategories are genuinely pretriangulated.
The two named inputs are projective-source Hom onto (Stacks 064B)
and the Verdier law for this *literal* second free construction,
not a universal claim about arbitrary strict-extension records. -/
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

include a h₁ in
theorem actualKoszulCohsSecondPerfectFullPre_of_ProjectiveHomOnto31
    (hMap : NativeBoundedProjectiveQAcHomOnto31 R) :
    (Q₁.dg.full
      (fun A : Subtype (nativeKoszulPerfectProjectiveLabel31 s) => A.val)).Pretriangulated := by
  refine ⟨actualKoszulCohsSecondPerfectFullShifts31 s Q₁,?_⟩
  apply actualKoszulCohsSecondPerfectFullCones_of_ProjectiveHomOnto31 s Q₁ a h₁ hMap
  intro A B Z f hc hf
  exact (actualKoszulCohsSecondDrinfeldNativeW_iff_conePerfect31 s Q₁ a h₁ f hc).mp hf

theorem actualKoszulCohsSecondDrinfeldLift_applyNamedVerdier31
    (hMap : NativeBoundedProjectiveQAcHomOnto31 R)
    (hNamed : Q₁.dg.Pretriangulated →
      (Q₁.dg.full
        (fun A : Subtype (nativeKoszulPerfectProjectiveLabel31 s) => A.val)).Pretriangulated →
      (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
        (actualKoszulCohsSecondDrinfeldRepresentedPerfect31 s Q₁)) :
    (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
      (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁) := by
  rw [actualKoszulCohsSecondDrinfeldNativeW_eq_representedPerfect31 s Q₁ a h₁]
  exact hNamed (actualKoszulCohsFirstDrinfeldLiftPretriangulated31 Q₁ a h₁)
    (actualKoszulCohsSecondPerfectFullPre_of_ProjectiveHomOnto31 s Q₁ a h₁ hMap)

#print axioms actualKoszulCohsSecondPerfectFullPre_of_ProjectiveHomOnto31
#print axioms actualKoszulCohsSecondDrinfeldLift_applyNamedVerdier31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
