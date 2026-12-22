import D5ActualPublishedCompletedKappaPointCover
import D5ActualOriginalOldZeroLabelledUnion

/-! The original algebraic Cartan-zero exceptional inverse image has
exactly the five marked component ranges. The field-cover hypothesis
in the preceding wrapper is now discharged on each literal affine
chart by the point's own residue field of its original prime. -/
open AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualOriginalOldZeroMarkedComponents_entire_range :
    (⋃ a : Fin 5, Set.range (actualOriginalOldZeroComponent K c i hi a).base) =
      (independentOldZeroCartanToBase K).base ⁻¹' Set.range (independentOldZeroClosedOriginPoint K).base :=
  actualOriginalOldZeroComponent_ranges K c i hi
    (actualPublishedCompletedKappa_markedComponents_cover K c i hi)

#print axioms actualOriginalOldZeroMarkedComponents_entire_range
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
