import D5ActualPublishedCompletedV2USixthWholeOriginalAugment
import D5ActualPublishedCompletedCechOverlap
import D5ActualCechZeroOriginalEntry

/-! The degree-zero closed cochain on the true published six-chart
cover glues uniquely to End of the same T. The two concrete mixed
restrictions of that cochain both read this very global element. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem nativeD5PublishedCompletedOrdered_coversZero :
    (⨆ b, nativeD5PublishedCompletedOrderedAtlas K c i hi b) = ⊤ := by
  apply le_antisymm le_top
  intro x _
  obtain ⟨a, y, hy⟩ := publishedCompletedSixCover_points K c i hi x
  obtain ⟨b, rfl⟩ := nativeD5SixChartIndex.surjective a
  apply le_iSup (nativeD5PublishedCompletedOrderedAtlas K c i hi) b
  change x ∈ Set.range (publishedCompletedSixIncl K c i hi (nativeD5SixChartIndex b)).base
  exact ⟨y, hy⟩

theorem nativeD5PublishedCompletedV2USixth_wholeOriginal_closed_reads
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (v : Slots (NativeActualCechEndSlot (nativeD5PublishedCompletedOrderedAtlas K c i hi) T) 0) :
    let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let P := nativeD5PublishedCompletedCechFaces K c i hi T hT
    let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
    letI : ∀ s, Module (Surface c) (NativeActualCechEndSlot A T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection A s) T
    delta (P.nonemptyRestrictions a).asStrict.edges 0 v = 0 →
    ∃! f : End T, nativeActualCechOriginalAugmentation T A a f = v ∧
      ∀ b, nativeD5PublishedCompletedV2USixth_originalSurface_endFace K c i hi T hT b
          (v (nativeD5PublishedCompletedMixedZeroSlot b)) =
        evalLinear (nativeD5PublishedCompletedMixedOpen K c i hi nativeD5PublishedCompletedMixedPair) T f := by
  let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let P := nativeD5PublishedCompletedCechFaces K c i hi T hT
  let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
  letI : ∀ s, Module (Surface c) (NativeActualCechEndSlot A T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection A s) T
  change (delta (P.nonemptyRestrictions a).asStrict.edges 0 v = 0) → _
  intro hclosed
  obtain ⟨F, hF, uniq⟩ := P.originalEntry_existsUnique_of_closed a
    (nativeD5PublishedCompletedOrdered_coversZero K c i hi)
    (nativeD5PublishedCompletedCechZeroOverlap K c i hi T hT) v hclosed
  have hAug (f : End T) : nativeActualCechOriginalAugmentation T A a f =
      NativeActualCechLocalizedFaces.originalEntry (U := A) (T := T) f :=
    funext fun s => nativeActualCechOriginalAugmentation_reads T A a f s
  have hv : nativeActualCechOriginalAugmentation T A a F = v := (hAug F).trans hF
  refine ⟨F, ⟨hv, ?_⟩, ?_⟩
  · intro b
    have hr := congrFun hv (nativeD5PublishedCompletedMixedZeroSlot b)
    exact (congrArg (fun x : NativeActualEndOnOpen T
        (nativeD5PublishedCompletedMixedOpen K c i hi (nativeD5PublishedCompletedMixedSingleton b)) =>
      nativeD5PublishedCompletedV2USixth_originalSurface_endFace K c i hi T hT b x) hr.symm).trans
      (nativeD5PublishedCompletedV2USixth_originalAugment_face K c i hi T hT F b)
  · intro f hf
    exact uniq f ((hAug f).symm.trans hf.1)

#print axioms nativeD5PublishedCompletedV2USixth_wholeOriginal_closed_reads
end HigherReconstruction.D5ActualAffine
end
