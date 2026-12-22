import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondPerfectFullCones31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondPerfectFullShifts31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondNativeWRepresentedCone31

/-! Independently prove pretriangulation of the actual full perfect
subcategory, on exactly the original Q₁ labels. The only named
map input here is the explicit projective Hom-on-to hypothesis. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))

include a h₁ in
theorem actualKoszulCohsSecondPerfectFullPre_of_ProjectiveHomOnto31
    (hMap : NativeBoundedProjectiveQAcHomOnto31 R) :
    (Q₁.dg.full (fun A : Subtype (nativeKoszulPerfectProjectiveLabel31 s) => A.val)).Pretriangulated :=
  ⟨actualKoszulCohsSecondPerfectFullShifts31 s Q₁,
    actualKoszulCohsSecondPerfectFullCones_of_ProjectiveHomOnto31 s Q₁ a h₁ hMap
      (fun _ hc hw => (actualKoszulCohsSecondDrinfeldNativeW_iff_conePerfect31 s Q₁ a h₁ _ hc).mp hw)⟩

#print axioms actualKoszulCohsSecondPerfectFullPre_of_ProjectiveHomOnto31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
