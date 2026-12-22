import D5ActualOriginalSixCompletedTimeMul
import D5ActualEndSlotsRegularScalar
import D5ActualPublishedCompletedCechFaces
import D5ActualOpenSpecSectionIsoOverOpen

/-! The same six ordered completed original chart openings, section
ring maps and chosen module T give time regularity in all End Čech
slots. This discharges the regularity input of specialization, not
the old augmentation exactness or the chosen bundle hypothesis. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
open HROriginalKMSixArcPairPrincipal HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedTime_on_singleton (a : Fin 6) :
    let X := publishedIndependentCompleted K c i hi
    let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let W := nativeAtlasFiniteIntersection U {a}
    let α := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
    Function.Injective (fun x : X.presheaf.obj (op W) => (nativeActualOpenBaseScalar α W (Local.time c) : X.presheaf.obj (op W)) * x) := by
  let X := publishedIndependentCompleted K c i hi
  let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let W := nativeAtlasFiniteIntersection U {a}
  let π := publishedIndependentCompletedContraction K c i hi
  let a₀ := nativeD5SixChartIndex a
  let A := CommRingCat.of (secondCompletedArcTensor c (originalSixSurfaceWhole K a₀) i hi)
  let j : Spec A ⟶ X := publishedCompletedSixIncl K c i hi a₀
  letI : IsOpenImmersion j := publishedCompletedSixIncl_open K c i hi a₀
  let b : CommRingCat.of (Local.BaseRing c) ⟶ A :=
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a₀) i hi)
  have same : W = j.opensRange := Finset.inf_singleton.trans (show U a = j.opensRange from rfl)
  let e := nativeActualOpenSpecSectionIso_overOpen j W same
  let w : X.presheaf.obj (op W) := nativeActualOpenBaseScalar (nativeActualContractionGammaHom π) W (Local.time c)
  have read : e.hom.hom w = b.hom (Local.time c) :=
    nativeActualOpenSpecSectionIso_overOpen_reads_scalar j W same π b
      (publishedCompletedSixIncl_reads_contraction K c i hi a₀) (Local.time c)
  intro x y hxy
  apply e.commRingCatIsoToRingEquiv.injective
  have eh := congrArg e.hom.hom hxy
  change e.hom.hom (w*x) = e.hom.hom (w*y) at eh
  rw [map_mul,map_mul,read] at eh
  exact originalSixCompletedTime_mul_injective c i hi a₀ eh

theorem nativeD5PublishedCompletedTime_regularInSameSlots
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (n : ℕ) :
    let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let α := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
    let E := NativeActualCechEndSlot U T
    letI : ∀ s, Module (Local.BaseRing c) (E s) := fun s =>
      (nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection U s) T).toModule
    Time.Regular (Local.time c) (Slots E n) :=
  (nativeD5PublishedCompletedCechFaces K c i hi T hT).endSlots_scalar_regular
    (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) (Local.time c)
    (nativeD5PublishedCompletedTime_on_singleton K c i hi) n

#print axioms nativeD5PublishedCompletedTime_on_singleton
#print axioms nativeD5PublishedCompletedTime_regularInSameSlots
end HigherReconstruction.D5ActualAffine
end
