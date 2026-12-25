import HigherReconstruction.PaperJoins.Sec081ActualCommonOldKarMcKayChoice81
import HigherReconstruction.PaperJoins.Sec081ActualOwnUDerivedPacketFactory81

/-! Both parameters share the one independently chosen old actual
derived source, tilting, and affine old→zero derived adjunction.
The per-parameter central derived category and standard affine
comparison are chosen separately on the actual central map. -/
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
variable (O : NativeActualCommonOldKarChoice81.{u,v,w} K)

/-- Standard actual D(O_zero), and actual affine derived pull/push
on the common original old→zero map. No selected target bundle
equation is a premise: Pold's ordinary unit is compared canonically
to the common actual η₀ by the C-lane internal helper. -/
structure NativeActualCommonOldZeroDerivedChoice81 where
  D₁ : Type v
  [cat : Category.{w} D₁]
  [zero : HasZeroMorphisms D₁]
  R₁ : NativeActualSchemeDerivedQCRead81 (independentOldZeroCartanScheme K) D₁
  Pold : letI := O.oldActualCat
    NativeActualAffineDerivedOrdinaryRead81 (independentOldZeroCartanToOld K)
      O.R₀.degree R₁.degree O.R₀.shift R₁.shift
      ⟨O.U,nativeActualAffineQC_of_pointwiseSplit O.old⟩

variable {O}
variable (Z : NativeActualCommonOldZeroDerivedChoice81 O)

def NativeActualCommonOldZeroDerivedChoice81.derivedAt
    (oldExt : O.OldCechRead81)
    (H : NativeActualPullbackExistence81.{u})
    (L : NativeActualAffinePullbackRead81.{u})
    (Awin : NativeActualStacks01SDAffineBaseChange.{u})
    (Aframes : NativeActualStacks03DOPullbackFrames81.{u})
    (c i : K) (hi : i^2 = -1)
    {D₂ : Type v} [Category.{w} D₂] [Preadditive D₂]
    (R₂ : NativeActualSchemeDerivedQCRead81 (publishedCompletedCentralSurface K c i hi) D₂)
    [Functor.Additive R₂.embed] [R₂.embed.ReflectsIsomorphisms]
    (Pcen : letI := Z.cat
      let A := O.pullsAt H L Awin Aframes c i hi
      NativeActualAffineDerivedOrdinaryRead81 (publishedWholeCentralToOldZero K c i hi)
        Z.R₁.degree R₂.degree Z.R₁.shift R₂.shift
        ⟨(O.oldZero H).U₀, nativeActualAffineQC_of_pointwiseSplit
          (nativeActualPointwiseFrames_of_canonicalPullback81 A.Aframes (O.oldZero H).η₀ A.hcZero A.old)⟩)
    (closedPB : NativeClosedScalarPullback81.{u})
    (descent : NativePoneCompatibleRankOneDescent81 K)
    (r : Fin 4)
    (qcPush : NativeClosedDirectImageAffineQC81.{u})
    (comparison : NativeCentralExceptionalPoneAffineCechComparison81 c i hi r R₂.embed R₂.shifts) :
    NativeOwnUDerivedForCor85 c i hi (O.oldZero H).η₀
      (O.pullsAt H L Awin Aframes c i hi) := by
  letI := O.oldActualCat
  letI := Z.cat
  letI := Z.zero
  exact nativeOwnUDerivedFromActualReads81 c i hi (O.oldZero H).η₀
    (O.pullsAt H L Awin Aframes c i hi)
    O.R₀ Z.R₁ R₂ O.tilts oldExt Z.Pold Pcen closedPB descent r qcPush comparison

#print axioms NativeActualCommonOldZeroDerivedChoice81.derivedAt
end HigherReconstruction.D5ActualAffine
end
