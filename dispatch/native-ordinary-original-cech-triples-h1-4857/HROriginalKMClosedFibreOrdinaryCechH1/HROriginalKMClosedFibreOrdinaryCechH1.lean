import HROriginalKMClosedFibreNativeCechH1
import HROriginalKMClosedFibreNativeTripleCocycle
import HROriginalKMClosedFibreFiniteChartIntersections

/-! The usual degree-one affine Čech cohomology of the original
closed fibre vanishes. This uses the ordered original pair
restrictions and the usual equation on the actual original
triple intersections, not an affine-test hypothesis supplied
by the caller. The comparison with derived sheaf cohomology
is the standard separate affine-cover theorem. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre
open HROriginalKMClosedAdjacentVPair
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem publishedClosedFibre_ordinaryCechH1_zero (z : ActualClosedFibreCechOne K c i hi)
    (hz : PublishedClosedFibreNativeTripleCocycle K c i hi z) :
    ∃ v : ActualClosedFibreCechZero K c i hi,
      (∀ a b (hab : a<b), actualClosedFibreCechVV K c i hi v a b = z.vv a b hab) ∧
      (∀ a, actualClosedFibreCechSixth K c i hi v a = z.sixth a) :=
  publishedClosedFibre_nativeCechH1_zero K c i hi z
    ((publishedClosedFibreNativeTripleCocycle_iff_affine K c i hi z).mp hz)

#print axioms publishedClosedFibre_ordinaryCechH1_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
