import HigherReconstruction.PaperJoins.Sec081KarOnConcretePrintedSourceNoDerivedIsoRead81
import HigherReconstruction.PaperJoins.Sec081CommonOriginalBaseFromExactChosenOld
import HigherReconstruction.PaperJoins.Sec081CommonActualGDComparisons

/-! Direct actual printed KM source. The same old U, on its original
scheme and in its original genuine unbounded derived realization R₀,
is inserted into the common source and all c,d physical witnesses.
There is no input target scheme, separate old category, derived pull
along an old-model automorphism or its unit. -/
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



structure NativeDirectPrintedKMKarRead81 (K : Type u) [Field K] [CharZero K] where
  Psrc : Type u
  [ring : Ring Psrc]
  [alg : Algebra (ActualCBHAffineTraceBase K) Psrc]
  D : Extended (signedCartan K) Psrc
  univ : Universal D
  U : (actualKMPrintedOverWire K).carrier.Modules
  point : NativeActualTPointwiseSplit U (⊤ : (actualKMPrintedOverWire K).carrier.Opens)
  j : nativeStructureModule (actualKMPrintedOverWire K).carrier ⟶ U
  p : U ⟶ nativeStructureModule (actualKMPrintedOverWire K).carrier
  split : j ≫ p = 𝟙 _
  alpha : letI := sourceTraceEnd (actualKMPrintedOverWire K) (readNamedParameter (actualKMPrintedOverWire K)) U
    Psrc ≃ₐ[ActualCBHAffineTraceBase K] (End U)ᵐᵒᵖ
  marked : MulOpposite.unop (alpha (D.E none)) = p ≫ j
  D₀ : Type v
  [cat0 : Category.{w} D₀]
  R₀ : NativeActualSchemeDerivedQCRead81 (actualKMPrintedOverWire K).carrier D₀
  tilts : Tilts R₀.shift (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩)

variable {K : Type u} [Field K] [CharZero K]
namespace NativeDirectPrintedKMKarRead81
variable (S : NativeDirectPrintedKMKarRead81.{u,v,w} K)

def old : NativeActualCommonOldKarChoice81.{u,v,w} K := by
  letI := S.ring
  letI := S.alg
  letI := S.cat0
  exact nativeOriginalOldKarChoiceOnConcretePrintedSource81 S.D S.univ
    S.U S.point S.j S.p S.split S.alpha S.marked S.R₀ S.tilts

/-- There is no second derived category or transported sheaf. -/
theorem old_bundle : S.old.U = S.U := rfl

#print axioms old
#print axioms old_bundle
end NativeDirectPrintedKMKarRead81

variable [IsLocalRing (centralRing K)]

structure NativeDirectPrintedKMCommonRead81 where
  source : NativeDirectPrintedKMKarRead81.{u,v,w} K
  Z : NativeActualCommonOldZeroDerivedChoice81 source.old
  oldExt : source.old.OldCechRead81
  H : NativeActualPullbackExistence81.{u}
  L : NativeActualAffinePullbackRead81.{u}
  Awin : NativeActualStacks01SDAffineBaseChange.{u}
  Aframes : NativeActualStacks03DOPullbackFrames81.{u}
  closedPB : NativeClosedScalarPullback81.{u}
  descent : NativePoneCompatibleRankOneDescent81 K
  qcPush : NativeClosedDirectImageAffineQC81.{u}
  tag0316 : AdicCompletionNoetherian0316.{u}
  McKay : NativeActualCommonCentralMcKayRef81 K

namespace NativeDirectPrintedKMCommonRead81
variable (N : NativeDirectPrintedKMCommonRead81.{u,v,w} (K:=K))

def base : NativeCommonOriginalBaseRead81.{u,v,w} K :=
  nativeCommonOriginalBaseFromItsChosenOld81 N.source.old N.Z N.oldExt
    N.H N.L N.Awin N.Aframes N.closedPB N.descent N.qcPush N.tag0316 N.McKay

theorem base_old : N.base.O = N.source.old := rfl
theorem base_U : N.base.O.U = N.source.U := rfl

variable (c i : K) (hi : i^2 = -1)
variable (S : N.base.CentralRead c i hi) (D : N.base.ProperGDComparisons c i hi)

theorem physicalAt :
    let G := N.base.geometry c i hi S D.toRead
    Nonempty (NativeD5WholeCentralSameOriginalUnits.ActualPaperPhysicalCor85Witness81
      (NativeOwnUCentralGDInputsForCor85.ownP (G:=G))
      (NativeOwnUCentralGDInputsForCor85.ownHC (G:=G)) N.base.O.Kar
      (NativeOwnUCentralGDInputsForCor85.ownD (G:=G))
      (NativeOwnUCentralGDInputsForCor85.ownFrames (G:=G)).2.2.2.2.2) :=
  N.base.physicalExists c i hi S D.toRead

#print axioms base
#print axioms base_old
#print axioms base_U
#print axioms physicalAt
end NativeDirectPrintedKMCommonRead81
end HigherReconstruction.D5ActualAffine
end
