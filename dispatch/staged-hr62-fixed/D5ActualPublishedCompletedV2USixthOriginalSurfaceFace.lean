import D5ActualPublishedCompletedOriginalSurfaceGamma
import D5ActualPublishedCompletedCechFaces

/-! The two original singleton faces into the V₂–sixth overlap
use the ordered completed atlas, with the same affine-arc Surface
scalar on both legs. false is the V₂ pivot and true the sixth U. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted
universe u

abbrev nativeD5PublishedCompletedV2USixthLeg : Bool → Fin 6
  | false => nativeD5SixChartIndex.symm (some (2 : Fin 5))
  | true => nativeD5SixChartIndex.symm none

abbrev nativeD5PublishedCompletedMixedSingleton (b : Bool) : Finset (Fin 6) :=
  {nativeD5PublishedCompletedV2USixthLeg b}

abbrev nativeD5PublishedCompletedMixedPair : Finset (Fin 6) :=
  insert (nativeD5PublishedCompletedV2USixthLeg true) (nativeD5PublishedCompletedMixedSingleton false)

theorem nativeD5PublishedCompletedMixedSingleton_nonempty (b : Bool) :
    (nativeD5PublishedCompletedMixedSingleton b).Nonempty :=
  ⟨nativeD5PublishedCompletedV2USixthLeg b, Finset.mem_singleton_self _⟩

theorem nativeD5PublishedCompletedMixedSingleton_subset (b : Bool) :
    nativeD5PublishedCompletedMixedSingleton b ⊆ nativeD5PublishedCompletedMixedPair := by
  cases b
  · intro d hd
    exact Finset.mem_insert_of_mem hd
  · intro d hd
    have e : d = nativeD5PublishedCompletedV2USixthLeg true := Finset.mem_singleton.mp hd
    rw [e]
    exact Finset.mem_insert_self _ _

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedV2USixth_originalSurface_scalar_face (b : Bool) (z : Surface c) :
    let X := publishedIndependentCompleted K c i hi
    let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let V := nativeAtlasFiniteIntersection A (nativeD5PublishedCompletedMixedSingleton b)
    let W := nativeAtlasFiniteIntersection A nativeD5PublishedCompletedMixedPair
    let h := nativeAtlasFiniteIntersection_subset A (nativeD5PublishedCompletedMixedSingleton_subset b)
    let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
    (X.presheaf.map (homOfLE h).op).hom (nativeActualOpenBaseScalar a V z) =
      nativeActualOpenBaseScalar a W z :=
  nativeActualOpenBaseScalar_face (nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi)
    (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi)
      (nativeD5PublishedCompletedMixedSingleton b))
    (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi)
      nativeD5PublishedCompletedMixedPair)
    (nativeAtlasFiniteIntersection_subset (nativeD5PublishedCompletedOrderedAtlas K c i hi)
      (nativeD5PublishedCompletedMixedSingleton_subset b)) z

#print axioms nativeD5PublishedCompletedMixedSingleton_subset
#print axioms nativeD5PublishedCompletedV2USixth_originalSurface_scalar_face
end HigherReconstruction.D5ActualAffine
end
