import HigherReconstruction.PaperJoins.Sec081CommonOriginalNativePhysicalAt
import HigherReconstruction.PaperJoins.Sec081ActualEndPositiveExtFromNamedCrepantGDAndSameTraceCech
import HigherReconstruction.PaperJoins.Sec081ActualZeroCartanEndSelfDualReflexiveFromNamedCrepantGD
/-! Independently supplied Grothendieck duality comparison maps at the actual
proper crepant contraction, after the original augmented row is known. Derive
the positive Ext vanishing and self-dualities used in the physical factory;
none of them is an input to this adapter. A generic duality theorem still
requires its usual hypotheses and the actual Ext/Čech comparison at the site. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5Contact.Formal.Geometry.Cech Time
open HROriginalKMOriginalCartanBase
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open Moment Moment.Transfer Extending Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction Summands
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open Fibre.McKay HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HROriginalKMMarkedP1 Chart HROriginalKMCompletedNoetherianInput
open HROriginalKMSixCompletedContraction HROriginalKMCompletedNoetherianInput
open HROriginalPublishedIndependentCompleted
open scoped TensorProduct
universe u v w
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] centralAlg local_ring HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth Disk.Ordered.scalars Fibre.MF.scalars central_local
attribute [local instance] Disk.tower Transfer.disk_finite Disk.fibre
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.residue



variable {K : Type u} [Field K] [CharZero K] [IsLocalRing (centralRing K)]


namespace NativeActualCechLocalizedFaces
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}
  {R : Type u} [CommRing R]

def ActualGlobalDualityZeroRead81 (P : NativeActualCechLocalizedFaces U T)
    (a : R →+* chartRing (⊤ : X.Opens)) : Prop :=
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Module R (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  Nonempty (Module.Dual R (End T) ≃ₗ[R] ↥(P.actualDualZeroCycles a))

theorem selfDualFromActualGlobalDualityZeroRead81
    (P : NativeActualCechLocalizedFaces U T) (a : R →+* chartRing (⊤ : X.Opens))
    (cover : (⨆ i,U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s)
        (nativeActualCechZeroOpen U t))
    (read : P.ActualGlobalDualityZeroRead81 a) :
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    Nonempty (End T ≃ₗ[R] Module.Dual R (End T)) := by
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Module R (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  exact ⟨(P.traceZeroEquivOfActualGlobalEnd a cover overlap).trans (Classical.choice read).symm⟩

end NativeActualCechLocalizedFaces

namespace NativeCommonOriginalBaseRead81
variable (B : NativeCommonOriginalBaseRead81.{u,v,w} K)
variable (c i : K) (hi : i ^ 2 = -1)
structure ProperGDComparisons : Prop where
  finiteEnd : letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T)
      Module.Finite (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T))
  completedZero : ∀ point : ∀ s,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T)
          ((nativeD5CompletedSixOrderedAtlas K c i hi) s),
      nativeActualOriginalAugmentedRow (nativeD5CompletedSixLocalizedFaces K c i hi
        (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T) point)
        (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) →
      (nativeD5CompletedSixLocalizedFaces K c i hi
        (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T) point).ActualGlobalDualityZeroRead81
        (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi))
  completedPositive : ∀ point : ∀ s,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T)
          ((nativeD5CompletedSixOrderedAtlas K c i hi) s),
      nativeActualOriginalAugmentedRow (nativeD5CompletedSixLocalizedFaces K c i hi
        (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T) point)
        (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) →
      letI : IsNoetherianRing (Local.BaseRing c) := actualD5CompletedTarget_noetherian_of_tag0316 c B.tag0316

      (nativeD5CompletedSixLocalizedFaces K c i hi
        (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T) point).NativeActualPositiveGrothendieckDualityInput81
        (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) finiteEnd
  centralTop : IsIso (publishedCompletedCentralSurface_toCentral K c i hi).appTop
  finite0 : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) (B.pulls c i hi).V₀
      Module.Finite (centralRing K) (End (B.pulls c i hi).V₀)
  centralZero : ∀ point : ∀ a,NativeActualTPointwiseSplit (B.pulls c i hi).V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a),
      nativeActualOriginalAugmentedRow (nativeD5PublishedCentralCechFaces K c i hi (B.pulls c i hi).V₀ point)
        (nativeD5PublishedCentralGamma K c i hi) →
      NativeD5PublishedCentralTraceZeroGD81 K c i hi (B.pulls c i hi).V₀ point

def ProperGDComparisons.toRead {B : NativeCommonOriginalBaseRead81.{u,v,w} K}
    {c i : K} {hi : i ^ 2 = -1} (D : B.ProperGDComparisons c i hi) :
    B.ProperGDRead c i hi := by
  let T := nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T
  let a := nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)
  refine { finiteEnd := D.finiteEnd, centralTop := D.centralTop, finite0 := D.finite0,
           selfDual := ?_, extVanish := ?_, selfDual0 := ?_ }
  · intro point row
    let Q := nativeD5CompletedSixLocalizedFaces K c i hi T point
    exact Q.selfDualFromActualGlobalDualityZeroRead81 a
      (nativeD5CompletedSixOrderedAtlas_cover K c i hi)
      (nativeD5CompletedSixCechZeroOverlap K c i hi T point) (D.completedZero point row)
  · intro point row
    letI : IsNoetherianRing (Local.BaseRing c) := actualD5CompletedTarget_noetherian_of_tag0316 c B.tag0316
    let Q := nativeD5CompletedSixLocalizedFaces K c i hi T point
    exact Q.originalActualFiniteEndAllPositiveExtFromOwnTraceCech81 a D.finiteEnd
      (D.completedPositive point row) (nativeActualSignedEndPositiveExactFromAugmented81 Q a row)
  · intro point row
    exact ⟨nativeD5PublishedCentralActualEndSelfDualOfGD81 K c i hi
      (B.pulls c i hi).V₀ point (D.centralZero point row)⟩

#print axioms ProperGDComparisons.toRead
end NativeCommonOriginalBaseRead81
end HigherReconstruction.D5ActualAffine
end
