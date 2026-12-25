import HigherReconstruction.PaperJoins.Sec081ActualCommonOldZeroDerivedAt81
import HigherReconstruction.PaperJoins.Sec081ActualOwnUGDAssembly81

/-! Build the actual §8.1 same-U physical witness, one parameter at a time.
The parameter-independent old Kar/McKay, derived, and affine input choices
are fixed once. The two parameter-specific reads below are, respectively,
ordinary derived/Čech facts on the central surface and proper-duality facts
on the computed pullbacks. None supplies a G, W, physical marking, tilting
on the new surface, simple-Ext ranks, or the desired comparison. -/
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

structure NativeCommonOriginalBaseRead81 (K : Type u) [Field K] [CharZero K]
    [IsLocalRing (centralRing K)] where
  O : NativeActualCommonOldKarChoice81.{u,v,w} K
  Z : NativeActualCommonOldZeroDerivedChoice81 O
  oldExt : O.OldCechRead81
  H : NativeActualPullbackExistence81.{u}
  L : NativeActualAffinePullbackRead81.{u}
  Awin : NativeActualStacks01SDAffineBaseChange.{u}
  Aframes : NativeActualStacks03DOPullbackFrames81.{u}
  closedPB : NativeClosedScalarPullback81.{u}
  descent : NativePoneCompatibleRankOneDescent81 K
  qcPush : NativeClosedDirectImageAffineQC81.{u}
  tag0316 : AdicCompletionNoetherian0316.{u}
  McKay : NativeActualCommonCentralMcKayRef81 K

variable (B : NativeCommonOriginalBaseRead81.{u,v,w} K)
variable (c i : K) (hi : i ^ 2 = -1)
namespace NativeCommonOriginalBaseRead81

def pulls := B.O.pullsAt B.H B.L B.Awin B.Aframes c i hi

structure CentralRead where
  D₂ : Type v
  [cat : Category.{w} D₂]
  [preadd : Preadditive D₂]
  R₂ : NativeActualSchemeDerivedQCRead81 (publishedCompletedCentralSurface K c i hi) D₂
  [embedAdd : Functor.Additive R₂.embed]
  [embedReflects : R₂.embed.ReflectsIsomorphisms]
  Pcen : letI := B.Z.cat
    let A := B.pulls c i hi
    NativeActualAffineDerivedOrdinaryRead81 (publishedWholeCentralToOldZero K c i hi)
      B.Z.R₁.degree R₂.degree B.Z.R₁.shift R₂.shift
      ⟨(B.O.oldZero B.H).U₀, nativeActualAffineQC_of_pointwiseSplit
        (nativeActualPointwiseFrames_of_canonicalPullback81 A.Aframes
          (B.O.oldZero B.H).η₀ A.hcZero A.old)⟩
  r : Fin 4
  comparison : NativeCentralExceptionalPoneAffineCechComparison81 c i hi r R₂.embed R₂.shifts

def centralDerived (S : B.CentralRead c i hi) :
    NativeOwnUDerivedForCor85 c i hi (B.O.oldZero B.H).η₀ (B.pulls c i hi) := by
  letI := S.cat
  letI := S.preadd
  letI := S.embedAdd
  letI := S.embedReflects
  exact B.Z.derivedAt B.oldExt B.H B.L B.Awin B.Aframes c i hi S.R₂ S.Pcen
    B.closedPB B.descent S.r B.qcPush S.comparison

structure ProperGDRead : Prop where
  finiteEnd : letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T)
      Module.Finite (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T))
  selfDual : ∀ point : ∀ s,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T)
          ((nativeD5CompletedSixOrderedAtlas K c i hi) s),
      nativeActualOriginalAugmentedRow (nativeD5CompletedSixLocalizedFaces K c i hi
        (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T) point)
        (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) →
      letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T)
      Nonempty (End (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T) ≃ₗ[Local.BaseRing c]
        Module.Dual (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T)))
  extVanish : ∀ point : ∀ s,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T)
          ((nativeD5CompletedSixOrderedAtlas K c i hi) s),
      nativeActualOriginalAugmentedRow (nativeD5CompletedSixLocalizedFaces K c i hi
        (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T) point)
        (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) →
      letI : IsNoetherianRing (Local.BaseRing c) := actualD5CompletedTarget_noetherian_of_tag0316 c B.tag0316
      letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T)
      letI := finiteEnd
      ∀ n : ℕ, Subsingleton (Depth.Trace.cochain (Local.BaseRing c) n (End (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T)))
  centralTop : IsIso (publishedCompletedCentralSurface_toCentral K c i hi).appTop
  finite0 : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) (B.pulls c i hi).V₀
      Module.Finite (centralRing K) (End (B.pulls c i hi).V₀)
  selfDual0 : ∀ point : ∀ a,NativeActualTPointwiseSplit (B.pulls c i hi).V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a),
      nativeActualOriginalAugmentedRow (nativeD5PublishedCentralCechFaces K c i hi (B.pulls c i hi).V₀ point)
        (nativeD5PublishedCentralGamma K c i hi) →
      letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) (B.pulls c i hi).V₀
      Nonempty (End (B.pulls c i hi).V₀ ≃ₗ[centralRing K] Module.Dual (centralRing K) (End (B.pulls c i hi).V₀))

def geometry (S : B.CentralRead c i hi) (D : B.ProperGDRead c i hi) :
    NativeOwnUCentralGDInputsForCor85 c i hi (B.O.oldZero B.H).η₀ := by
  letI := B.McKay.addSref
  letI := B.McKay.modSref
  exact (B.pulls c i hi).assembleNativeOwnUCentralGD81 (B.centralDerived c i hi S)
    B.tag0316 D.finiteEnd D.selfDual D.extVanish D.centralTop D.finite0 D.selfDual0
    B.McKay.Sref B.McKay.std

theorem physicalExists (S : B.CentralRead c i hi) (D : B.ProperGDRead c i hi) :
    let G := B.geometry c i hi S D
    Nonempty (NativeD5WholeCentralSameOriginalUnits.ActualPaperPhysicalCor85Witness81
      (NativeOwnUCentralGDInputsForCor85.ownP (G:=G))
      (NativeOwnUCentralGDInputsForCor85.ownHC (G:=G)) B.O.Kar
      (NativeOwnUCentralGDInputsForCor85.ownD (G:=G))
      (NativeOwnUCentralGDInputsForCor85.ownFrames (G:=G)).2.2.2.2.2) :=
  NativeOwnUCentralGDInputsForCor85.ownWitness (G:=B.geometry c i hi S D) B.O.Kar

#print axioms centralDerived
#print axioms geometry
#print axioms physicalExists
end NativeCommonOriginalBaseRead81
end HigherReconstruction.D5ActualAffine
end
