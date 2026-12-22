import D5ActualKMSpinPlusWallULocalizedAxis
import D5ActualWallLocalizedPrincipalKernel
import D5ActualWallLocalizedMapSurjective
import D5ActualLocalizationRegularScalar

/-! The U-side kernel in the actual original localized wall chart
is the single nonzerodivisor Z+b₃². The map is surjective onto
the chosen original U line open, not onto a substituted target. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallUAxisGenerator : ActualKMSpinPlusWallUAmbientOpen K :=
  algebraMap (ActualKMSpinPlusWallUPlane K) (ActualKMSpinPlusWallUAmbientOpen K)
    (MvPolynomial.X true - MvPolynomial.C (actualKMSpinPlusWallUAxisZ K))

theorem actualKMSpinPlusWallUAxisGenerator_read :
    actualKMSpinPlusWallUAxisGenerator K =
      algebraMap (ActualKMSpinPlusWallUPlane K) (ActualKMSpinPlusWallUAmbientOpen K)
        (MvPolynomial.X true + MvPolynomial.C ((actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5)))^2)) := by
  rw [actualKMSpinPlusWallUAxisGenerator,actualKMSpinPlusWallUAxisZ,map_neg,sub_neg_eq_add]

private theorem actualKMSpinPlusWallUAxisLocalization_target :
    IsLocalization.Away (actualKMSpinPlusWallUPlaneAxis K (actualKMSpinPlusWallUAmbientD K))
      (ActualKMSpinPlusWallUSixthOpen K) := by
  rw [actualKMSpinPlusWallUAmbientD_reads_original]
  infer_instance

theorem actualKMSpinPlusWallULocalizedAxis_ker :
    RingHom.ker (actualKMSpinPlusWallULocalizedAxis K) =
      Ideal.span ({actualKMSpinPlusWallUAxisGenerator K} : Set (ActualKMSpinPlusWallUAmbientOpen K)) := by
  letI := actualKMSpinPlusWallUAxisLocalization_target K
  exact actualWallLocalizedPrincipalKernel (actualKMSpinPlusWallUAmbientD K)
    (MvPolynomial.X true - MvPolynomial.C (actualKMSpinPlusWallUAxisZ K))
    (actualKMSpinPlusWallUPlaneAxis K) (actualKMSpinPlusWallULocalizedAxis K)
    (actualKMSpinPlusWallULocalizedAxis_base K) (actualWallUPlaneAxisMap_ker _)

theorem actualKMSpinPlusWallULocalizedAxis_surjective :
    Function.Surjective (actualKMSpinPlusWallULocalizedAxis K) := by
  letI := actualKMSpinPlusWallUAxisLocalization_target K
  exact actualWallLocalizedMapSurjective (actualKMSpinPlusWallUAmbientD K)
    (actualKMSpinPlusWallUPlaneAxis K) (actualKMSpinPlusWallULocalizedAxis K)
    (actualKMSpinPlusWallULocalizedAxis_base K) (actualWallUPlaneAxisMap_surjective _)

theorem actualKMSpinPlusWallUAxisGenerator_regular :
    IsLeftRegular (actualKMSpinPlusWallUAxisGenerator K) :=
  actualLocalization_mul_injective_of_mul_injective (Submonoid.powers (actualKMSpinPlusWallUAmbientD K))
    (MvPolynomial.X true - MvPolynomial.C (actualKMSpinPlusWallUAxisZ K))
    (actualWallUPlaneAxis_regular _)

#print axioms actualKMSpinPlusWallUAxisGenerator_read
#print axioms actualKMSpinPlusWallULocalizedAxis_ker
#print axioms actualKMSpinPlusWallULocalizedAxis_surjective
#print axioms actualKMSpinPlusWallUAxisGenerator_regular
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
