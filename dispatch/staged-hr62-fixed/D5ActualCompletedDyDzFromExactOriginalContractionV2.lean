import D5ActualCompletedDyDzWitnessFromOriginal
import HROriginalKMOriginalSixOffAffine

/-! Transport the actual original dy and dz cartesian inverse
charts along the actual contraction's completion. Both inserted
witnesses are for the same original six completed scheme and
the marked regular pair, without a chart-existence premise. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSixOffAffine HROriginalKMSixArcGlued HROriginalKMSixCompletedContraction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5Completed_actual_dy_principalWitness :
    Nonempty (NativeActualContractionPrincipalWitness
      (originalSixCompletedContraction K c i hi) (Local.dy c)) :=
  nativeD5CompletedDyWitness_of_original_fullSection K c i hi
    (originalSixArcOffDyLift c i hi) (originalSixArcOffDy_isPullback c i hi)

theorem nativeD5Completed_actual_dz_principalWitness :
    Nonempty (NativeActualContractionPrincipalWitness
      (originalSixCompletedContraction K c i hi) (Local.dz c)) :=
  nativeD5CompletedDzWitness_of_original_fullSection K c i hi
    (originalSixArcOffDzLift c i hi) (originalSixArcOffDz_isPullback c i hi)

#print axioms nativeD5Completed_actual_dy_principalWitness
#print axioms nativeD5Completed_actual_dz_principalWitness
end HigherReconstruction.D5ActualAffine
end
