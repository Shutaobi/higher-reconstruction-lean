import D5ActualPublishedCompletedIsoCechFixture
import D5ActualTransportOriginalPointwiseFrames

/-! The pointwise frames on the fixed independently published
completed T supply its native transported frames, on the literal
same inherited six opens. They are not a second input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedFrames_on_same_native
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (a : Fin 6) :
    NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T)
      (nativeD5CompletedSixOrderedAtlas K c i hi a) := by
  let e := nativeToPublishedIndependentCompleted K c i hi
  let U := nativeD5CompletedSixOrderedAtlas K c i hi a
  let V := nativeD5PublishedCompletedOrderedAtlas K c i hi a
  have first : V = e.inv ⁻¹ᵁ U := nativeD5PublishedCompletedAtlas_eq_inverseNative K c i hi a
  have read : e.hom ⁻¹ᵁ V = U :=
    (congrArg (fun W => e.hom ⁻¹ᵁ W) first).trans (nativeActualIso_doublePreimage e.symm U)
  exact read ▸ nativeActualTransportPointwiseFrames e (point a)

#print axioms nativeD5PublishedCompletedFrames_on_same_native
end HigherReconstruction.D5ActualAffine
end
