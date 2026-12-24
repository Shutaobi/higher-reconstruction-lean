import D5ActualPublishedCompletedMarkedDeleteFromNamedDuality
import D5ActualPublishedEndAsNativeAlgEquiv
import HigherReconstruction.PaperJoins.Sec081OriginalSectionsThroughFreeProjector
import HigherReconstruction.GMDepth
import HigherReconstruction.GNResult
import HigherReconstruction.GHNonfree
import HigherReconstruction.PaperJoins.Sec081ActualPublishedMarkedQRColumnsOffFromSameNamedDuality
import HigherReconstruction.PaperJoins.Sec081ActualEndPositiveExtFromNamedCrepantGDAndSameTraceCech

/-! The actual published M_c used by the checked canonical deletion
is MCM. The native same-bundle trace and positive duality are used
only on the fixed transported published T; its computed weak sequence
is carried along the already checked contraction-linear End equivalence.
The actual original free column and complement are kept literally.
This is the published-model variant of the native MCM argument. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction
open HROriginalKMCompletedNoetherianInput HROriginalPublishedIndependentCompleted
open FiniteQuotient.Recognition.Periodic
open Moment.Transfer
universe u
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.local_ring
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i^2=-1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable (j : nativeStructureModule (publishedIndependentCompleted K c i hi)⟶T)
variable (p : T⟶nativeStructureModule (publishedIndependentCompleted K c i hi))
variable (split : j≫p=𝟙 _)
variable (D : NativeD5PublishedCompletedExactTraceInputs K c i hi T)
local notation "R₀" => Local.BaseRing c
local notation "aN" => nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)
local notation "a" => nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
local notation "TN" => nativeD5PublishedBundleAsNative K c i hi T
local notation "UN" => nativeD5CompletedSixOrderedAtlas K c i hi
local notation "M₀" => NativeD5PublishedCompletedMarkedComplement K c i hi j p split

theorem actualD5PublishedOwnCanonicalComplementMCMFromSameCrepantDuality81
    (posGD : letI : IsNoetherianRing R₀ := actualD5CompletedTarget_noetherian_of_tag0316 c D.tag0316
      (nativeD5CompletedSixLocalizedFaces K c i hi TN D.point).NativeActualPositiveGrothendieckDualityInput81 aN D.finiteEnd)
    (ex : ∀ n : ℕ,Function.Exact
      ((nativeD5CompletedSixLocalizedFaces K c i hi TN D.point).signedEndDelta aN n)
      ((nativeD5CompletedSixLocalizedFaces K c i hi TN D.point).signedEndDelta aN (n+1)))
    (e : Option Moment.V→End T) (mc : Restriction.McKay e) :
    letI := nativeActualGlobalEndBaseAlgebra a T
    letI := nativeD5PublishedCompletedComplementModule K c i hi j p split
    GeometryMap.MCM c (End T) ∧ GeometryMap.Result c M₀ := by
  letI : IsNoetherianRing R₀ := actualD5CompletedTarget_noetherian_of_tag0316 c D.tag0316
  letI := nativeActualGlobalEndBaseAlgebra aN TN
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalSectionBaseModule a T
  letI := D.finiteEnd
  letI : ∀ s,Module R₀ (NativeActualCechCovectorSlot UN TN s) :=
    fun s => nativeActualCechCovectorBaseModule aN UN TN s
  let P := nativeD5CompletedSixLocalizedFaces K c i hi TN D.point
  obtain ⟨d0⟩ := D.traceZeroDuality
  let self : End TN≃ₗ[R₀]Module.Dual R₀ (End TN) :=
    (P.traceZeroEquivOfActualGlobalEnd aN (nativeD5CompletedSixOrderedAtlas_cover K c i hi)
      (nativeD5CompletedSixCechZeroOverlap K c i hi TN D.point)).trans d0.symm
  have van := P.originalActualFiniteEndAllPositiveExtFromOwnTraceCech81 aN D.finiteEnd posGD ex
  have ext1 := Depth.Trace.positive_vanish R₀ 0 (End TN) (van 0)
  have weakN := Depth.Trace.positive_depth self ext1 (Local.depth_three c)
  let ψ := nativeD5PublishedEndAsNativeAlgEquiv K c i hi T
  have weak := Depth.Trace.retract ψ.toLinearMap ψ.symm.toLinearMap
    (LinearMap.ext fun _ => ψ.symm_apply_apply _) _ weakN
  letI : Module.Finite R₀ (End T) := Module.Finite.of_surjective ψ.symm.toLinearMap ψ.symm.surjective
  letI := nativeD5PublishedCompletedComplementModule K c i hi j p split
  have all : GeometryMap.AllColumns c (End T) := by
    intro V _ _ _ inc pr sp
    letI : Module.Finite R₀ V := Module.Finite.of_surjective pr (fun x =>
      ⟨inc x,DFunLike.congr_fun sp x⟩)
    have wv := Depth.Trace.retract inc pr sp _ weak
    have reg := Depth.Trace.regular_of_weak (Local.in_maximal c) wv
    exact ⟨reg,[Local.time c,Local.dz c,Local.dy c],rfl,Local.in_maximal c,reg⟩
  have qb := nativeD5PublishedCompletedEndPush_of_named_traceZero K c i hi j p split D
  let q := nativeD5PublishedCompletedMarkedEndEquiv K c i hi j p split qb
  obtain ⟨J,hJ,_,_⟩ := actualD5PublishedMarkedPushColumnOffAndFreeFromNamedDuality81 K c i hi j p split D
  let eval : End T→ₗ[R₀](R₀×M₀) := (LinearMap.applyₗ (R:=R₀) ((1,0):R₀×M₀)).comp q.toLinearMap
  letI : Module.Finite R₀ (R₀×M₀) := Module.Finite.of_surjective eval
    (fun x => ⟨J x,hJ x⟩)
  have nf := Restriction.nonfree q.toRingEquiv mc
  exact GeometryMap.end_output q.toAlgHom J hJ all q.bijective (fun hf => nf inferInstance)

#print axioms actualD5PublishedOwnCanonicalComplementMCMFromSameCrepantDuality81
end HigherReconstruction.D5ActualAffine
end
