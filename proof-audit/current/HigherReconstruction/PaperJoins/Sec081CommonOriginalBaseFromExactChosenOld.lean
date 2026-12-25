import HigherReconstruction.PaperJoins.Sec081CommonOriginalNativePhysicalAt
/-! Install the already constructed old Kar source once. Unlike selecting
Classical.choice from an existential containing this O, this constructor
keeps its U, its derived realization and its marked O summand definitionally
equal to the chosen source-transport output. All later old-zero and
per-parameter inputs have exactly this common O as an argument. -/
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


def nativeCommonOriginalBaseFromItsChosenOld81
    (O : NativeActualCommonOldKarChoice81.{u,v,w} K)
    (Z : NativeActualCommonOldZeroDerivedChoice81 O)
    (oldExt : O.OldCechRead81)
    (H : NativeActualPullbackExistence81.{u}) (L : NativeActualAffinePullbackRead81.{u})
    (Awin : NativeActualStacks01SDAffineBaseChange.{u})
    (Aframes : NativeActualStacks03DOPullbackFrames81.{u})
    (closedPB : NativeClosedScalarPullback81.{u})
    (descent : NativePoneCompatibleRankOneDescent81 K)
    (qcPush : NativeClosedDirectImageAffineQC81.{u})
    (tag0316 : AdicCompletionNoetherian0316.{u})
    (McKay : NativeActualCommonCentralMcKayRef81 K) :
    NativeCommonOriginalBaseRead81.{u,v,w} K :=
  { O := O
    Z := Z
    oldExt := oldExt
    H := H
    L := L
    Awin := Awin
    Aframes := Aframes
    closedPB := closedPB
    descent := descent
    qcPush := qcPush
    tag0316 := tag0316
    McKay := McKay }

#print axioms nativeCommonOriginalBaseFromItsChosenOld81
end HigherReconstruction.D5ActualAffine
end
