import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectFamilyLiftedImageForward31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectFamilyLiftedImageReverse31

/-! Join the two exact inclusions for the original represented-perfect
denominator on the same first-localization functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
set_option maxRecDepth 4700

def nativeAllKoszulPerfectFamily_eq_liftedRepresentedImage31
    (s : Fibre k R F) (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
    (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
      (actualKoszulCohsHZeroQuasi31 F)) :=
  le_antisymm
    (nativeAllKoszulPerfectFamily_le_liftedRepresentedImage31 s Q₁ a h₁)
    (nativeAllKoszulLiftedRepresentedImage_le_perfectFamily31 s Q₁ a h₁)

#print axioms nativeAllKoszulPerfectFamily_eq_liftedRepresentedImage31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
