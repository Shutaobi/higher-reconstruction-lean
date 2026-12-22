import D5ActualTransportGlobalEndPush
import D5ActualPublishedCompletedMarkedEndEquiv

/-! Transfer the actual native six-chart contraction's pushforward
comparison to its independently glued original counterpart via the
verified geometric isomorphism over the same completed target. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
local notation "E" => nativeToPublishedIndependentCompleted K c i hi
local notation "πn" => originalSixCompletedContraction K c i hi
local notation "πp" => publishedIndependentCompletedContraction K c i hi

theorem nativeD5PublishedCompletedEndPush_from_native
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (native : Function.Bijective (nativeActualGlobalEndPush (nativeActualContractionGammaHom πn)
      ((nativeActualBundleTransportAlongIso E).obj T))) :
    NativeD5PublishedCompletedActualEndPushBijective K c i hi T := by
  have s : E.inv ≫ πn = πp := by
    rw [← nativeToPublishedIndependentCompleted_reads_contraction K c i hi,
      ← Category.assoc, E.inv_hom_id, Category.id_comp]
  exact nativeActualTransportGlobalEndPush_bijective E πn πp s T native

#print axioms nativeD5PublishedCompletedEndPush_from_native
end HigherReconstruction.D5ActualAffine
end
