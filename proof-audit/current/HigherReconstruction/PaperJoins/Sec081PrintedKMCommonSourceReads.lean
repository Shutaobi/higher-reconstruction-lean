import HigherReconstruction.PaperJoins.Sec081OriginalSignedKarSourceOnPrintedKM
/-! The quantified source data now range over the actual printed KM model.
No field is an input scheme, over-wire isomorphism or alternative parameter
projection. All standard source theorem inputs are placed on that original
graph, with its verified coordinate map. The base/old and later witnesses
are constructed from this one choice without a resampling. -/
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
open HROriginalKMPrincipalRingScheme
open Moment.Transfer.Extending
open HigherReconstruction.D5ActualAffine.KarMarkedSourceIso81
universe u v w
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] centralAlg local_ring HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth Disk.Ordered.scalars Fibre.MF.scalars central_local
attribute [local instance] Disk.tower Transfer.disk_finite Disk.fibre
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.residue



structure NativePrintedKMKarSourceRead81 (K : Type u) [Field K] [CharZero K] where
  Psrc : Type u
  [ring : Ring Psrc]
  [alg : Algebra (ActualCBHAffineTraceBase K) Psrc]
  D : Extended (signedCartan K) Psrc
  univ : Universal D
  U : (actualPrintedKMNamedGraph81 K).carrier.Modules
  point : NativeActualTPointwiseSplit U (⊤ : (actualPrintedKMNamedGraph81 K).carrier.Opens)
  j : nativeStructureModule (actualPrintedKMNamedGraph81 K).carrier ⟶ U
  p : U ⟶ nativeStructureModule (actualPrintedKMNamedGraph81 K).carrier
  split : j ≫ p = 𝟙 _
  alpha : letI := sourceTraceEnd (overWireFromActualNamedOldGraph (actualPrintedKMNamedGraph81 K)) (namedDenseGraphTraceProjection81 (actualPrintedKMNamedGraph81 K)) U
    Psrc ≃ₐ[ActualCBHAffineTraceBase K] (End U)ᵐᵒᵖ
  marked : MulOpposite.unop (alpha (D.E none)) = p ≫ j
  D₀ : Type v
  D₁ : Type v
  [cat0 : Category.{w} D₀]
  [cat1 : Category.{w} D₁]
  [zero1 : HasZeroMorphisms D₁]
  R₀ : NativeActualSchemeDerivedQCRead81 (actualPrintedKMNamedGraph81 K).carrier D₀
  R₁ : NativeActualSchemeDerivedQCRead81 (independentOldRawScheme K) D₁
  tilts : Tilts R₀.shift (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩)
  read : NativeActualAffineDerivedOrdinaryRead81 (actualPrintedKMNamedGraph81 K).independentIso.hom
    R₀.degree R₁.degree R₀.shift R₁.shift
    ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩
  unit : (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩) ≅
    read.push.obj (read.pull.obj (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩))


variable {K : Type u} [Field K] [CharZero K]
namespace NativePrintedKMKarSourceRead81
variable (S : NativePrintedKMKarSourceRead81.{u,v,w} K)

def signedSource : NativeOriginalSignedKarSource81.{u,v,w} K := by
  letI := S.ring
  letI := S.alg
  letI := S.cat0
  letI := S.cat1
  letI := S.zero1
  exact originalSignedKarSourceOnPrintedKM81 S.D S.univ
    S.U S.point S.j S.p S.split S.alpha S.marked S.R₀ S.R₁ S.tilts S.read S.unit

theorem signedSource_geometry :
    S.signedSource.G = overWireFromActualNamedOldGraph (actualPrintedKMNamedGraph81 K) := rfl

#print axioms signedSource
#print axioms signedSource_geometry
end NativePrintedKMKarSourceRead81

variable [IsLocalRing (centralRing K)]

structure NativePrintedKMCommonRead81 where
  source : NativePrintedKMKarSourceRead81.{u,v,w} K
  Z : NativeActualCommonOldZeroDerivedChoice81 source.signedSource.old
  oldExt : source.signedSource.old.OldCechRead81
  H : NativeActualPullbackExistence81.{u}
  L : NativeActualAffinePullbackRead81.{u}
  Awin : NativeActualStacks01SDAffineBaseChange.{u}
  Aframes : NativeActualStacks03DOPullbackFrames81.{u}
  closedPB : NativeClosedScalarPullback81.{u}
  descent : NativePoneCompatibleRankOneDescent81 K
  qcPush : NativeClosedDirectImageAffineQC81.{u}
  tag0316 : AdicCompletionNoetherian0316.{u}
  McKay : NativeActualCommonCentralMcKayRef81 K

namespace NativePrintedKMCommonRead81
variable (N : NativePrintedKMCommonRead81.{u,v,w} (K:=K))

def signedCommon : NativeOriginalSignedCommonRead81.{u,v,w} (K:=K) :=
  { source := N.source.signedSource
    Z := N.Z
    oldExt := N.oldExt
    H := N.H
    L := N.L
    Awin := N.Awin
    Aframes := N.Aframes
    closedPB := N.closedPB
    descent := N.descent
    qcPush := N.qcPush
    tag0316 := N.tag0316
    McKay := N.McKay }

#print axioms signedCommon
end NativePrintedKMCommonRead81
end HigherReconstruction.D5ActualAffine
end
