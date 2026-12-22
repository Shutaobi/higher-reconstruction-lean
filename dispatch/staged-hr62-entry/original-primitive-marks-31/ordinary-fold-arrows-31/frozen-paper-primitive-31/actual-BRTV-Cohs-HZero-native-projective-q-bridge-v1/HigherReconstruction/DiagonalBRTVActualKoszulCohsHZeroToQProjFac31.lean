import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroToQProj31
import HigherReconstruction.Mathlib.CategoryTheory.Whiskering

/-! The canonical H⁰ projection just constructed really agrees with the original strict qProj on the same ordinary arrows, naturally and without a replacement localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem actualKoszulCohsHZeroToQProj_mapStrict31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    (actualKoszulCohsHZeroToQProj31 F).map
        ((actualKoszulCohsStrictToHZero31 F).map f) = (actualKoszulCohsProjectiveQ31 F).map f :=
  actualKoszulCohsHZeroQProjClass_read31 f

def actualKoszulCohsHZeroToQProj_fac31 (F : P k I) :
    actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsHZeroToQProj31 F ≅ actualKoszulCohsProjectiveQ31 F :=
  NatIso.ofComponents (fun A => Iso.refl ((actualKoszulCohsProjectiveQ31 F).obj A)) (by
    intro A B f
    change (actualKoszulCohsHZeroToQProj31 F).map ((actualKoszulCohsStrictToHZero31 F).map f) ≫ 𝟙 _ =
      𝟙 _ ≫ (actualKoszulCohsProjectiveQ31 F).map f
    simpa only [Category.comp_id,Category.id_comp] using actualKoszulCohsHZeroToQProj_mapStrict31 f)

#print axioms actualKoszulCohsHZeroToQProj_mapStrict31
#print axioms actualKoszulCohsHZeroToQProj_fac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
