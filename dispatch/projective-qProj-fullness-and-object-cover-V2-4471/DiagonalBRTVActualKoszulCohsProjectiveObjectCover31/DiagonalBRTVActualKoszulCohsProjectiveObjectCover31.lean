import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictProjectiveCategory31
import HigherReconstruction.DiagonalBRTVActualBRTVCohsProjectiveCover31

/-! Exact objectwise coverage of the original native q31 by its
bounded termwise projective strict subcategory after localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

omit [Fintype I] in
theorem actualKoszulCohsProjectiveComparison_obj31 (A : actualKoszulFiniteProjectiveObj31 F) :
    (actualKoszulCohsProjectiveComparison31 F).obj ((actualKoszulCohsProjectiveQ31 F).obj A) =
      (q31 F).obj A.val :=
  congrArg (fun T : actualKoszulFiniteProjectiveObj31 F ⥤ derived31 F => T.obj A)
    (actualKoszulCohsProjectiveComparison_fac31 F)

theorem actualKoszulCohsProjectiveComparison_essSurj31 (a : Affine F) (Y : derived31 F) :
    ∃ X : actualKoszulCohsProjectiveDerived31 F,
      Nonempty ((actualKoszulCohsProjectiveComparison31 F).obj X ≅ Y) := by
  let M := (Localization.Construction.objEquiv (quasi31 F)).symm Y
  have hm : (q31 F).obj M = Y := (Localization.Construction.objEquiv (quasi31 F)).apply_symm_apply Y
  obtain ⟨T,hT,⟨e⟩⟩ := actualBRTVCohsProjectiveCover_localized31 a M
  let T' : actualKoszulFiniteProjectiveObj31 F := ⟨T,hT⟩
  exact ⟨(actualKoszulCohsProjectiveQ31 F).obj T',
    ⟨eqToIso (actualKoszulCohsProjectiveComparison_obj31 T') ≪≫ e ≪≫ eqToIso hm⟩⟩

#print axioms actualKoszulCohsProjectiveComparison_essSurj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
