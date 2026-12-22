import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroDescentNatIso31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroDerivedMaps31

/-! The genuine projective quasi-isomorphism localization agrees with the ordinary localization of the actual dg source's H⁰, preserving the same ordinary arrows. This is only the ordinary input for the named first dg quotient comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u v w
variable {k I : Type u} [Field k] {F : P k I}

variable (F : P k I)

def actualKoszulCohsHZeroDerivedEquiv31 :
    actualKoszulCohsProjectiveDerived31 F ≌ ActualKoszulCohsHZeroDerived31 F := by
  let Q := actualKoszulCohsProjectiveQ31 F
  let q := actualKoszulCohsHZeroQ31 F
  let p := actualKoszulCohsStrictToHZero31 F
  let H := actualKoszulCohsHZeroToQProj31 F
  let X := actualKoszulCohsQProjToHZeroDerived31 F
  let Y := actualKoszulCohsHZeroDerivedToQProj31 F
  let hx : Q ⋙ X ≅ p ⋙ q := eqToIso (actualKoszulCohsQProjToHZeroDerived_fac31 F)
  let hy : q ⋙ Y ≅ H := eqToIso (actualKoszulCohsHZeroDerivedToQProj_fac31 F)
  let hz : p ⋙ H ≅ Q := actualKoszulCohsHZeroToQProj_fac31 F
  let u : Q ⋙ 𝟭 _ ≅ Q ⋙ (X ⋙ Y) :=
    Functor.rightUnitor Q ≪≫ hz.symm ≪≫ Functor.isoWhiskerLeft p hy.symm ≪≫
      (Functor.associator p q Y).symm ≪≫ Functor.isoWhiskerRight hx.symm Y ≪≫ Functor.associator Q X Y
  let n : p ⋙ (H ⋙ X) ≅ p ⋙ q :=
    (Functor.associator p H X).symm ≪≫ Functor.isoWhiskerRight hz X ≪≫ hx
  let c : q ⋙ (Y ⋙ X) ≅ q ⋙ 𝟭 _ :=
    (Functor.associator q Y X).symm ≪≫ Functor.isoWhiskerRight hy X ≪≫
      actualKoszulCohsHZero_descentNatIso31 (H ⋙ X) q n ≪≫ (Functor.rightUnitor q).symm
  exact CategoryTheory.Equivalence.mk X Y
    (Localization.liftNatIso Q (actualKoszulCohsProjectiveQuasi31 F) _ _ (𝟭 _) (X ⋙ Y) u)
    (Localization.liftNatIso q (actualKoszulCohsHZeroQuasi31 F) _ _ (Y ⋙ X) (𝟭 _) c)

#print axioms actualKoszulCohsHZeroDerivedEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
