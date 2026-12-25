import HigherReconstruction.PaperJoins.Sec081CommonOldKarChoiceFromSignedSourceIso
import HigherReconstruction.PaperJoins.Sec081CommonOriginalBaseFromExactChosenOld
/-! Source-model data only. This record describes the independent Kar19
choice in its genuine signed Cartan presentation plus ordinary derived
readings on that very source and its fixed over-wire isomorphism. Its
common old and base packets are constructed internally, not selected
a second time from Nonempty. -/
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



structure NativeOriginalSignedKarSource81 (K : Type u) [Field K] [CharZero K] where
  G : OverWire K
  ρ : G.carrier ⟶ Spec (CommRingCat.of (ActualCBHAffineTraceBase K))
  rhoRead : ρ = readNamedParameter G
  Psrc : Type u
  [ring : Ring Psrc]
  [alg : Algebra (ActualCBHAffineTraceBase K) Psrc]
  D : Extended (signedCartan K) Psrc
  univ : Universal D
  U : G.carrier.Modules
  point : NativeActualTPointwiseSplit U (⊤ : G.carrier.Opens)
  j : nativeStructureModule G.carrier ⟶ U
  p : U ⟶ nativeStructureModule G.carrier
  split : j ≫ p = 𝟙 _
  alpha : letI := sourceTraceEnd G ρ U
    Psrc ≃ₐ[ActualCBHAffineTraceBase K] (End U)ᵐᵒᵖ
  marked : MulOpposite.unop (alpha (D.E none)) = p ≫ j
  D₀ : Type v
  D₁ : Type v
  [cat0 : Category.{w} D₀]
  [cat1 : Category.{w} D₁]
  [zero1 : HasZeroMorphisms D₁]
  R₀ : NativeActualSchemeDerivedQCRead81 G.carrier D₀
  R₁ : NativeActualSchemeDerivedQCRead81 (independentOldRawScheme K) D₁
  tilts : Tilts R₀.shift (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩)
  read : NativeActualAffineDerivedOrdinaryRead81 G.independentIso.hom
    R₀.degree R₁.degree R₀.shift R₁.shift
    ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩
  unit : (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩) ≅
    read.push.obj (read.pull.obj (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩))

variable {K : Type u} [Field K] [CharZero K]
namespace NativeOriginalSignedKarSource81
variable (S : NativeOriginalSignedKarSource81.{u,v,w} K)

def old : NativeActualCommonOldKarChoice81.{u,v,w} K := by
  letI := S.ring
  letI := S.alg
  letI := S.cat0
  letI := S.cat1
  letI := S.zero1
  exact nativeOriginalOldKarChoiceFromSignedSourceIso81 S.G S.ρ S.D S.univ S.rhoRead
    S.U S.point S.j S.p S.split S.alpha S.marked S.R₀ S.R₁ S.tilts S.read S.unit

theorem old_bundle : S.old.U = transportedBundle S.G S.U := rfl

#print axioms old
#print axioms old_bundle
end NativeOriginalSignedKarSource81

variable [IsLocalRing (centralRing K)]

structure NativeOriginalSignedCommonRead81 where
  source : NativeOriginalSignedKarSource81.{u,v,w} K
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

namespace NativeOriginalSignedCommonRead81
variable (C : NativeOriginalSignedCommonRead81.{u,v,w} (K:=K))

def base : NativeCommonOriginalBaseRead81.{u,v,w} K :=
  nativeCommonOriginalBaseFromItsChosenOld81 C.source.old C.Z C.oldExt
    C.H C.L C.Awin C.Aframes C.closedPB C.descent C.qcPush C.tag0316 C.McKay

theorem base_old : C.base.O = C.source.old := rfl

#print axioms base
#print axioms base_old
end NativeOriginalSignedCommonRead81
end HigherReconstruction.D5ActualAffine
end
