import D5ActualPublishedCompletedV2USixthOriginalSurfaceFace

/-! Both actual End face maps of the completed mixed overlap are
linear over the same original affine-arc Surface. Their underlying
maps are the 4397 localizations for this very T and these very opens. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev nativeD5PublishedCompletedMixedOpen (s : Finset (Fin 6)) :
    (publishedIndependentCompleted K c i hi).Opens :=
  nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s

def nativeD5PublishedCompletedV2USixth_originalSurface_endFace
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (b : Bool) :
    let V := nativeD5PublishedCompletedMixedOpen K c i hi (nativeD5PublishedCompletedMixedSingleton b)
    let W := nativeD5PublishedCompletedMixedOpen K c i hi nativeD5PublishedCompletedMixedPair
    let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
    letI : Module (Surface c) (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseModule a V T
    letI : Module (Surface c) (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseModule a W T
    NativeActualEndOnOpen T V →ₗ[Surface c] NativeActualEndOnOpen T W :=
  nativeActualEndLocalization_baseLinear (nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi)
    (nativeD5PublishedCompletedMixedOpen K c i hi (nativeD5PublishedCompletedMixedSingleton b))
    (nativeD5PublishedCompletedMixedOpen K c i hi nativeD5PublishedCompletedMixedPair)
    (nativeAtlasFiniteIntersection_subset (nativeD5PublishedCompletedOrderedAtlas K c i hi)
      (nativeD5PublishedCompletedMixedSingleton_subset b)) T
    ((nativeD5PublishedCompletedCechFaces K c i hi T hT).face
      (nativeD5PublishedCompletedMixedSingleton_nonempty b) (nativeD5PublishedCompletedMixedSingleton_subset b))

theorem nativeD5PublishedCompletedV2USixth_originalSurface_endFace_reads
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (b : Bool)
    (f : NativeActualEndOnOpen T
      (nativeD5PublishedCompletedMixedOpen K c i hi (nativeD5PublishedCompletedMixedSingleton b))) :
    nativeD5PublishedCompletedV2USixth_originalSurface_endFace K c i hi T hT b f =
      ((nativeD5PublishedCompletedCechFaces K c i hi T hT).face
        (nativeD5PublishedCompletedMixedSingleton_nonempty b) (nativeD5PublishedCompletedMixedSingleton_subset b)).map f :=
  rfl

#print axioms nativeD5PublishedCompletedV2USixth_originalSurface_endFace
#print axioms nativeD5PublishedCompletedV2USixth_originalSurface_endFace_reads
end HigherReconstruction.D5ActualAffine
end
