import D5ActualPublishedCompletedV2USixthWholeOriginalEqualizer

/-! On the actual published six-cover, identify a specified End element by every augmentation singleton. The exact closedness and all singleton reads are inputs. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedOriginalAugment_unique_of_singletons
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (F : End T)
    (v : Slots (NativeActualCechEndSlot (nativeD5PublishedCompletedOrderedAtlas K c i hi) T) 0) :
    let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
    let P := nativeD5PublishedCompletedCechFaces K c i hi T point
    letI : ∀ s, Module (Surface c) (NativeActualCechEndSlot A T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection A s) T
    (∀ s : Intersection 6 0, nativeActualCechOriginalAugmentation T A a F s = v s) →
    delta (P.nonemptyRestrictions a).asStrict.edges 0 v = 0 →
    ∀ f : End T,
      (nativeActualCechOriginalAugmentation T A a f = v ∧
        ∀ b, nativeD5PublishedCompletedV2USixth_originalSurface_endFace K c i hi T point b
            (v (nativeD5PublishedCompletedMixedZeroSlot b)) =
          evalLinear (nativeD5PublishedCompletedMixedOpen K c i hi nativeD5PublishedCompletedMixedPair) T f) ↔
      f = F := by
  let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
  let P := nativeD5PublishedCompletedCechFaces K c i hi T point
  letI : ∀ s, Module (Surface c) (NativeActualCechEndSlot A T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection A s) T
  change (∀ s : Intersection 6 0, nativeActualCechOriginalAugmentation T A a F s = v s) →
    (delta (P.nonemptyRestrictions a).asStrict.edges 0 v = 0) → _
  intro slots closed
  have augF : nativeActualCechOriginalAugmentation T A a F = v := funext slots
  have mixF : ∀ b, nativeD5PublishedCompletedV2USixth_originalSurface_endFace K c i hi T point b
      (v (nativeD5PublishedCompletedMixedZeroSlot b)) =
    evalLinear (nativeD5PublishedCompletedMixedOpen K c i hi nativeD5PublishedCompletedMixedPair) T F := by
    intro b
    have hr := congrFun augF (nativeD5PublishedCompletedMixedZeroSlot b)
    exact (congrArg (fun x : NativeActualEndOnOpen T
        (nativeD5PublishedCompletedMixedOpen K c i hi (nativeD5PublishedCompletedMixedSingleton b)) =>
      nativeD5PublishedCompletedV2USixth_originalSurface_endFace K c i hi T point b x) hr.symm).trans
      (nativeD5PublishedCompletedV2USixth_originalAugment_face K c i hi T point F b)
  obtain ⟨G, _, unique⟩ :=
    nativeD5PublishedCompletedV2USixth_wholeOriginal_closed_reads K c i hi T point v closed
  intro f
  constructor
  · intro hf
    exact (unique f hf).trans (unique F ⟨augF, mixF⟩).symm
  · intro hf
    subst f
    exact ⟨augF, mixF⟩

#print axioms nativeD5PublishedCompletedOriginalAugment_unique_of_singletons
end HigherReconstruction.D5ActualAffine
end
