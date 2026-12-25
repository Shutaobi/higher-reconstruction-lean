import HigherReconstruction.PaperJoins.Sec081OriginalSignedKarSourceFromActualDenseGraph
import HigherReconstruction.PaperJoins.Sec081KMActualPrintedDenseGlobalGraph81
/-! The original printed KM map picks the geometric source itself. There
is now no abstract choice of a named geometric graph, nor a hypothesized
over-wire isomorphism. The remaining source choice is the published basic
Kar/VdB tilting bundle and its marked End on this actual simultaneous
resolution, with standard derived read data. -/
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





variable (K : Type u) [Field K] [CharZero K]

def actualPrintedKMNamedGraph81 : NativeD5NamedOldGraphInput K :=
  nativeD5IndependentOldActualGraphInput K

theorem actualPrintedKMNamedGraph_denseReads81 :
    (actualPrintedKMNamedGraph81 K).dense ≫ (actualPrintedKMNamedGraph81 K).ambient =
      printedKMActualDenseGraph K :=
  independentOldRaw_is_closure_of_printed_KM_graph K

variable {K}
def originalSignedKarSourceOnPrintedKM81
    {Psrc : Type u} [Ring Psrc] [Algebra (ActualCBHAffineTraceBase K) Psrc]
    (D : Extended (signedCartan K) Psrc) (hD : Universal D)
    (U : (actualPrintedKMNamedGraph81 K).carrier.Modules) (point : NativeActualTPointwiseSplit U (⊤ : (actualPrintedKMNamedGraph81 K).carrier.Opens))
    (j : nativeStructureModule (actualPrintedKMNamedGraph81 K).carrier ⟶ U)
    (p : U ⟶ nativeStructureModule (actualPrintedKMNamedGraph81 K).carrier)
    (hs : j ≫ p = 𝟙 _)
    (α : letI := sourceTraceEnd (overWireFromActualNamedOldGraph (actualPrintedKMNamedGraph81 K)) (namedDenseGraphTraceProjection81 (actualPrintedKMNamedGraph81 K)) U
      Psrc ≃ₐ[ActualCBHAffineTraceBase K] (End U)ᵐᵒᵖ)
    (h₀ : MulOpposite.unop (α (D.E none)) = p ≫ j)
    {D₀ D₁ : Type v} [Category.{w} D₀] [Category.{w} D₁] [HasZeroMorphisms D₁]
    (R₀ : NativeActualSchemeDerivedQCRead81 (actualPrintedKMNamedGraph81 K).carrier D₀)
    (R₁ : NativeActualSchemeDerivedQCRead81 (independentOldRawScheme K) D₁)
    (tilts : Tilts R₀.shift (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩))
    (read : NativeActualAffineDerivedOrdinaryRead81 (actualPrintedKMNamedGraph81 K).independentIso.hom
      R₀.degree R₁.degree R₀.shift R₁.shift
      ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩)
    (unit : (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩) ≅
      read.push.obj (read.pull.obj (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩))) :
    NativeOriginalSignedKarSource81.{u,v,w} K :=
  originalSignedKarSourceFromActualDenseGraph81 (actualPrintedKMNamedGraph81 K)
    D hD U point j p hs α h₀ R₀ R₁ tilts read unit

#print axioms actualPrintedKMNamedGraph_denseReads81
#print axioms originalSignedKarSourceOnPrintedKM81
end HigherReconstruction.D5ActualAffine
end
