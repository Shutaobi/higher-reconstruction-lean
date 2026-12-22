import D5ActualPublishedCompletedV2USixthOriginalSurfaceEndFace
import D5ActualCechOriginalAugmentationAlg

/-! The ordinary End augmentation of the true published six-chart
cover reads the same global endomorphism on both legs of its exact
V₂–sixth mixed face. The coefficient ring is the original affine
Surface, not an auxiliary presentation of the overlap. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted
universe u

def nativeD5PublishedCompletedMixedZeroSlot (b : Bool) : Intersection 6 0 :=
  ⟨nativeD5PublishedCompletedMixedSingleton b, by simp [nativeD5PublishedCompletedMixedSingleton]⟩

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedV2USixth_originalAugment_face
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (F : End T) (b : Bool) :
    let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
    let i₀ := nativeActualCechOriginalAugmentation T A a
    nativeD5PublishedCompletedV2USixth_originalSurface_endFace K c i hi T hT b
        (i₀ F (nativeD5PublishedCompletedMixedZeroSlot b)) =
      evalLinear (nativeD5PublishedCompletedMixedOpen K c i hi nativeD5PublishedCompletedMixedPair) T F := by
  let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
  let i₀ := nativeActualCechOriginalAugmentation T A a
  let P := nativeD5PublishedCompletedCechFaces K c i hi T hT
  let V := nativeD5PublishedCompletedMixedOpen K c i hi (nativeD5PublishedCompletedMixedSingleton b)
  let W := nativeD5PublishedCompletedMixedOpen K c i hi nativeD5PublishedCompletedMixedPair
  let hs := nativeD5PublishedCompletedMixedSingleton_nonempty b
  let h := nativeD5PublishedCompletedMixedSingleton_subset b
  let q : W ≤ V := nativeAtlasFiniteIntersection_subset A h
  let d := nativeD5PublishedCompletedV2USixth_originalSurface_endFace K c i hi T hT b
  have hread : i₀ F (nativeD5PublishedCompletedMixedZeroSlot b) = evalLinear V T F :=
    nativeActualCechOriginalAugmentation_reads T A a F (nativeD5PublishedCompletedMixedZeroSlot b)
  calc
    _ = d (evalLinear V T F) := congrArg (fun x : NativeActualEndOnOpen T V => d x) hread
    _ = (P.face hs h).map (evalLinear V T F) :=
      nativeD5PublishedCompletedV2USixth_originalSurface_endFace_reads K c i hi T hT b (evalLinear V T F)
    _ = _ := nativeActualEndLocalization_reads_actualSheafEnd V W q T (P.denominators hs h)
      (P.ringLoc hs h) (P.modLoc hs h) F (P.face hs h)

#print axioms nativeD5PublishedCompletedMixedZeroSlot
#print axioms nativeD5PublishedCompletedV2USixth_originalAugment_face
end HigherReconstruction.D5ActualAffine
end
