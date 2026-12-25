import HigherReconstruction.PaperJoins.Sec081CommonOriginalNativePhysicalAt

/-! Choose one old (ordinary complex) geometry before either curve parameter.
Only the independently reviewed old Kar/VdB existence and ordinary McKay
classification are existential. Canonical sheaf/derived comparison data are
indexed by that exact selected old realization. The declaration does not
postulate a NativeCommonOriginalBaseRead81 or any target-side conclusion. -/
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


def nativeCommonOriginalBaseFromNamedExistences81
    (oldEx : NativeNamedKarOldChoiceExistence81.{u,v,w} K)
    (mckEx : NativeNamedCommonCentralMcKayExistence81 K)
    (oldExt : (Classical.choice oldEx).OldCechRead81)
    (oldZeroRead : Nonempty (NativeActualCommonOldZeroDerivedChoice81 (Classical.choice oldEx)))
    (H : NativeActualPullbackExistence81.{u}) (L : NativeActualAffinePullbackRead81.{u})
    (Awin : NativeActualStacks01SDAffineBaseChange.{u})
    (Aframes : NativeActualStacks03DOPullbackFrames81.{u})
    (closedPB : NativeClosedScalarPullback81.{u})
    (descent : NativePoneCompatibleRankOneDescent81 K)
    (qcPush : NativeClosedDirectImageAffineQC81.{u})
    (tag0316 : AdicCompletionNoetherian0316.{u}) :
    NativeCommonOriginalBaseRead81.{u,v,w} K :=
  { O := Classical.choice oldEx
    Z := Classical.choice oldZeroRead
    oldExt := oldExt
    H := H
    L := L
    Awin := Awin
    Aframes := Aframes
    closedPB := closedPB
    descent := descent
    qcPush := qcPush
    tag0316 := tag0316
    McKay := Classical.choice mckEx }

#print axioms nativeCommonOriginalBaseFromNamedExistences81
end HigherReconstruction.D5ActualAffine
end
