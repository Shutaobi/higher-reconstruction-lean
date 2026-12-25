import HigherReconstruction.PaperJoins.Sec081OriginalSignedSourceCommonReads
import HigherReconstruction.PaperJoins.Sec081SignedKarOverWireFromNamedDenseGraph

/-! The actual named graph, with literal dense-graph readings and faithful
closed affine charts, now supplies the common Kar-source geometry. The
over-wire isomorphism is a theorem on that input, never a field of a
second unrelated geometry object. The parameter projection is the actual
named graph Cartan map followed by the computed signed six/five-coordinate
Spec isomorphism. The source End, free summand and tilting assumptions are
on the selected Kar bundle over this same geometric map. -/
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




variable {K : Type u} [Field K] [CharZero K] (G : NativeD5NamedOldGraphInput K)

def namedDenseGraphTraceProjection81 :
    G.carrier ⟶ Spec (CommRingCat.of (ActualCBHAffineTraceBase K)) :=
  G.cartan ≫ exactSpecMap (originalKMFullAffineMomentBaseAlgEquiv K).toRingEquiv.toRingHom

theorem namedDenseGraphTraceProjection_reads81 :
    namedDenseGraphTraceProjection81 G =
      readNamedParameter (overWireFromActualNamedOldGraph G) := by
  change (G.wire ≫ exactSpecMap (originalBToSurface K)) ≫
      exactSpecMap (originalKMFullAffineMomentBaseAlgEquiv K).toRingEquiv.toRingHom =
    G.wire ≫ Spec.map (CommRingCat.ofHom ((originalBToSurface K).comp
      (originalKMFullAffineMomentBaseAlgEquiv K).toRingEquiv.toRingHom))
  rw [Category.assoc,exactSpecMap,exactSpecMap,←Spec.map_comp,←CommRingCat.ofHom_comp]

def originalSignedKarSourceFromActualDenseGraph81
    {Psrc : Type u} [Ring Psrc] [Algebra (ActualCBHAffineTraceBase K) Psrc]
    (D : Extended (signedCartan K) Psrc) (hD : Universal D)
    (U : G.carrier.Modules) (point : NativeActualTPointwiseSplit U (⊤ : G.carrier.Opens))
    (j : nativeStructureModule G.carrier ⟶ U)
    (p : U ⟶ nativeStructureModule G.carrier)
    (hs : j ≫ p = 𝟙 _)
    (α : letI := sourceTraceEnd (overWireFromActualNamedOldGraph G) (namedDenseGraphTraceProjection81 G) U
      Psrc ≃ₐ[ActualCBHAffineTraceBase K] (End U)ᵐᵒᵖ)
    (h₀ : MulOpposite.unop (α (D.E none)) = p ≫ j)
    {D₀ D₁ : Type v} [Category.{w} D₀] [Category.{w} D₁] [HasZeroMorphisms D₁]
    (R₀ : NativeActualSchemeDerivedQCRead81 G.carrier D₀)
    (R₁ : NativeActualSchemeDerivedQCRead81 (independentOldRawScheme K) D₁)
    (tilts : Tilts R₀.shift (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩))
    (read : NativeActualAffineDerivedOrdinaryRead81 G.independentIso.hom
      R₀.degree R₁.degree R₀.shift R₁.shift
      ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩)
    (unit : (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩) ≅
      read.push.obj (read.pull.obj (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩))) :
    NativeOriginalSignedKarSource81.{u,v,w} K :=
  { G := overWireFromActualNamedOldGraph G
    ρ := namedDenseGraphTraceProjection81 G
    rhoRead := namedDenseGraphTraceProjection_reads81 G
    Psrc := Psrc
    ring := inferInstance
    alg := inferInstance
    D := D
    univ := hD
    U := U
    point := point
    j := j
    p := p
    split := hs
    alpha := α
    marked := h₀
    D₀ := D₀
    D₁ := D₁
    cat0 := inferInstance
    cat1 := inferInstance
    zero1 := inferInstance
    R₀ := R₀
    R₁ := R₁
    tilts := tilts
    read := read
    unit := unit }

#print axioms namedDenseGraphTraceProjection_reads81
#print axioms originalSignedKarSourceFromActualDenseGraph81
end HigherReconstruction.D5ActualAffine
end
