import HROriginalKMSixArcWireCartesian
import HROriginalKMSixCompletedCartesian

/-! Past the two native cartesian steps, the full marked completed
family is the same original model base changed along the composite
from its completed contraction ring. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedOverWire

open GenericDoubleRoot Weyl Singular
open HROriginalKMSixArcToOld HROriginalKMSixArcWireCartesian HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
open HROriginalKMSixCompletedCartesian HROriginalFirstWire HROriginalSecondSixthGlue
open HROriginalKMOriginalWireArcEquation HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t i : K) (hi : i ^ 2 = -1)

theorem originalSixCompleted_global_cartesian_over_wire :
    IsPullback (originalSixCompletedToArc K t i hi ≫ originalSixArcToOld K t)
      (originalSixCompletedContraction K t i hi)
      (literalSixChartToFirst K ≫ toOriginalHypersurface K)
      (originalSixCompletedAdicMap K t ≫ exactSpecMap (wireToAffineArc t i hi)) :=
  (originalSixCompleted_global_cartesian K t i hi).paste_horiz (originalSixArc_global_cartesian_over_wire K t i hi)

#print axioms originalSixCompleted_global_cartesian_over_wire

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedOverWire
