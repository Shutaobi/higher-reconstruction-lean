import D5ActualPublishedCentralCechFaces
import D5ActualCechOriginalHZeroAlgebra
import D5ActualContractionGammaHomNaturality

/-! The End algebra of the original sheaf restricted to the genuine
t=0 surface is the equalizer of the actual ordered central affine
charts, with the true central scalar map. This is a degree-zero
claim, not the comparison with the completed algebra modulo t. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev nativeD5PublishedCentralGamma :
    centralRing K →+* chartRing (⊤ : (publishedCompletedCentralSurface K c i hi).Opens) :=
  nativeActualContractionGammaHom (publishedCompletedCentralSurface_toCentral K c i hi)

theorem nativeD5PublishedCentralEnd_HZero
    (T : (publishedCompletedCentralSurface K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCentralOrderedAtlas K c i hi a)) :
    let U := nativeD5PublishedCentralOrderedAtlas K c i hi
    let α := nativeD5PublishedCentralGamma K c i hi
    letI : Algebra (centralRing K) (End T) := nativeActualGlobalEndBaseAlgebra α T
    letI : ∀ s, Algebra (centralRing K) (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection U s) T
    let β := nativeActualCechOriginalAugmentation T U α
    let r := ((nativeD5PublishedCentralCechFaces K c i hi T hT).nonemptyRestrictions α).asStrict.edges
    (∀ z, z ∈ β.range ↔ delta r 0 z = 0) ∧
    ∃ e : End T ≃ₐ[centralRing K] β.range,
      ∀ f, (e f : Slots (NativeActualCechEndSlot U T) 0) = β f :=
  (nativeD5PublishedCentralCechFaces K c i hi T hT).originalHZero_algebra_from_actual_cover
    (nativeD5PublishedCentralGamma K c i hi) (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi T hT)

#print axioms nativeD5PublishedCentralEnd_HZero
end HigherReconstruction.D5ActualAffine
end
