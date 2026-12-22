import HigherReconstruction.DiagonalBRTVNativeAllKoszulProjectiveRawDenom31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondPerfectFullCones31

/-! Move the exact Q₁ perfect-endpoint criterion across the
verified natural iso on original projective strict arrows. -/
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

include Q₁ a h₁ in
theorem nativeAllKoszulPerfectFamily_of_projectiveEndpoints31
    (hMap : NativeBoundedProjectiveQAcHomOnto31 R)
    {A B : actualKoszulFiniteProjectiveObj31 F} (g : A ⟶ B)
    (hA : nativeKoszulPerfectProjectiveLabel31 s A)
    (hB : nativeKoszulPerfectProjectiveLabel31 s B) :
    nativeKoszulPerfectConeFamily31 s ((q31 F).map (show A.val ⟶ B.val from g)) := by
  let x : Q₁.dg.Hom A B 0 := (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q₁).map g
  have h := actualKoszulCohsSecondNativeW_of_PerfectEndpoints31 s Q₁ a h₁ hMap x hA hB
  let e := originalArrowIsoOfNatIso31 (nativeAllKoszulProjectiveStrictFac31 Q₁ a h₁) g
  exact (nativeKoszulPerfectFamily_arrowIso_iff31 s e).mp h

#print axioms nativeAllKoszulPerfectFamily_of_projectiveEndpoints31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
