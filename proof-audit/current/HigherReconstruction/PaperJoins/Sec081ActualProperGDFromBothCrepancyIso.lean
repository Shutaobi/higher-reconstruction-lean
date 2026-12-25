import HigherReconstruction.PaperJoins.Sec081ActualSameProperGDTraceCechHomChain
import HigherReconstruction.PaperJoins.Sec081NativeCompletedCrepancyTransportExactIso
import HigherReconstruction.PaperJoins.Sec081ActualCommonOldZeroCompletedCentralGD

/-! Build, rather than separately assume, the physical factory's
ProperGDComparisons. The original independent completed contraction's
crepancy is transported through the exact canonical native graph iso.
The central one is constructed from the same old form and exact
old-zero scheme using the very same D_QC models as central tilting.
The affine Ext and local trace-Cech reads are independently named
ordinary derived comparison statements, joined across actual proper GD. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech Time
open HROriginalKMOriginalCartanBase HROriginalKMIndependentOldRawAtlas
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction HROriginalKMCompletedNoetherianInput
open Moment Moment.Transfer Extending Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction Summands
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open Fibre.McKay HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HROriginalKMPrincipalRingScheme
open NativeActualCechLocalizedFaces
universe u v w
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] centralAlg local_ring HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth Disk.Ordered.scalars Fibre.MF.scalars central_local
attribute [local instance] Disk.tower Transfer.disk_finite Disk.fibre
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.residue

variable {K : Type u} [Field K] [CharZero K] [IsLocalRing (centralRing K)]
variable (B : NativeCommonOriginalBaseRead81.{u,v,w} K)
variable {c i : K} {hi : i^2 = -1}
variable (S : B.CentralRead c i hi)
variable {old : NativeOriginalKMRationalResidueRead81 K}
variable {top : NativeOriginalKMArcTopRead81 c i hi old}
variable {top0 : NativeOriginalKMZeroTopRead81 old}
variable (D : NativeOriginalKMCrepancyGDRead81.{u,v,w} c i hi old top)
variable (G : NativeOriginalCompletedNativeGDTransport81 D)
variable (Z : NativeOriginalKMCentralGDRead81 B S old top0)

local notation "Un" => nativeD5CompletedSixOrderedAtlas K c i hi
local notation "an" => nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)
local notation "U0" => nativeD5PublishedCentralOrderedAtlas K c i hi
local notation "a0" => nativeD5PublishedCentralGamma K c i hi

/-- Remaining standard ordinary inputs. The finite global End assertions
are proper coherent pushforward; the central top iso is the normal
proper-birational pushforward of the structure sheaf. Neither supplies
a duality or Ext comparison. The other fields are independent base and
site Hom model reads, not a comparison between them. -/
structure NativeOriginal81ProperGDExactInputs where
  [yAdd : Preadditive D.Yc.QC]
  [xAdd : Preadditive G.Xn.QC]
  [yLin : Linear (Local.BaseRing c) D.Yc.QC]
  [xLin : Linear (Local.BaseRing c) G.Xn.QC]
  [y0Add : Preadditive Z.Yc.QC]
  [x0Add : Preadditive (original81CompletedCentralQC B S).QC]
  [y0Lin : Linear (centralRing K) Z.Yc.QC]
  [x0Lin : Linear (centralRing K) (original81CompletedCentralQC B S).QC]
  finiteEnd : letI := nativeActualGlobalEndBaseAlgebra an (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T);
    Module.Finite (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T))
  finite0 : letI := nativeActualGlobalEndBaseAlgebra a0 ((B.pulls c i hi).V₀);
    Module.Finite (centralRing K) (End ((B.pulls c i hi).V₀))
  centralTop : IsIso (publishedCompletedCentralSurface_toCentral K c i hi).appTop
  completed : ∀ point : ∀ a,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T) (Un a),
    letI : IsNoetherianRing (Local.BaseRing c) := actualD5CompletedTarget_noetherian_of_tag0316 c B.tag0316;
    NativeActualProperEndIndependentGDReads81
      (originalSixCompletedContraction K c i hi) D.Yc G.Xn G.nativeSharp
      (nativeD5CompletedSixLocalizedFaces K c i hi (nativeD5PublishedBundleAsNative K c i hi (B.pulls c i hi).T) point) an finiteEnd
  central : ∀ point : ∀ a,NativeActualTPointwiseSplit ((B.pulls c i hi).V₀) (U0 a),
    NativeActualProperEndZeroGDReads81
      (publishedCompletedCentralSurface_toCentral K c i hi) Z.Yc
      (original81CompletedCentralQC B S) Z.fcSharp
      (nativeD5PublishedCentralCechFaces K c i hi ((B.pulls c i hi).V₀) point) a0

variable {B S D G Z}

def NativeOriginal81ProperGDExactInputs.toComparisons
    (Q : NativeOriginal81ProperGDExactInputs B S D G Z) :
    B.ProperGDComparisons c i hi := by
  letI := Q.yAdd
  letI := Q.xAdd
  letI := Q.yLin
  letI := Q.xLin
  letI := Q.y0Add
  letI := Q.x0Add
  letI := Q.y0Lin
  letI := Q.x0Lin
  refine
    { finiteEnd := Q.finiteEnd
      centralTop := Q.centralTop
      finite0 := Q.finite0
      completedZero := ?_
      completedPositive := ?_
      centralZero := ?_ }
  · intro point row
    letI : IsNoetherianRing (Local.BaseRing c) := actualD5CompletedTarget_noetherian_of_tag0316 c B.tag0316
    exact (Q.completed point).toNativeActualProperEndZeroGDReads81.zeroRead row G.crepant
  · intro point row
    letI : IsNoetherianRing (Local.BaseRing c) := actualD5CompletedTarget_noetherian_of_tag0316 c B.tag0316
    exact (Q.completed point).positiveRead row G.crepant
  · intro point row
    exact (Q.central point).zeroRead row Z.completedCrepantIso

#print axioms NativeOriginal81ProperGDExactInputs.toComparisons
end HigherReconstruction.D5ActualAffine
end
