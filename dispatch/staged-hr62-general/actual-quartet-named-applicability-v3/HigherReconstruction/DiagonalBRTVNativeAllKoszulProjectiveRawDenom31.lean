import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectFamilyArrowIso31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectLabel31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldRProjectiveRead31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondNativeWRepresentedCone31

/-! The same projective raw K-cone criterion, now read before Q₁.
The tracked arrow square is the verified exact whole strict factor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable [Fintype I]
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
set_option maxRecDepth 4700

def nativeAllKoszulProjectiveStrictFac31 :
    (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q₁ ⋙
      (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁).functor) ≅
      (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) :=
  Functor.isoWhiskerRight (eqToIso (actualKoszulCohsFirstDrinfeldLiftStrictDirect_eq31 Q₁).symm)
    (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁).functor ≪≫
  actualKoszulCohsFirstDrinfeldNativeStrictFac31 Q₁ a h₁

include Q₁ a h₁ in
theorem nativeAllKoszulPerfectFamily_on_projective31
    {A B : actualKoszulFiniteProjectiveObj31 F} (g : A ⟶ B) :
    nativeKoszulPerfectConeFamily31 s ((q31 F).map (show A.val ⟶ B.val from g)) ↔
      nativeAllKoszulPerfectLabel31 s (nativeKoszulCone31 (show A.val ⟶ B.val from g)) := by
  let J := actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q₁
  let x : Q₁.dg.Hom A B 0 := J.map g
  let e := originalArrowIsoOfNatIso31 (nativeAllKoszulProjectiveStrictFac31 Q₁ a h₁) g
  have hc := actualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31 Q₁ g
  exact (nativeKoszulPerfectFamily_arrowIso_iff31 s e).symm.trans
    (actualKoszulCohsSecondDrinfeldNativeW_iff_conePerfect31 s Q₁ a h₁ x hc)

#print axioms nativeAllKoszulProjectiveStrictFac31
#print axioms nativeAllKoszulPerfectFamily_on_projective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
