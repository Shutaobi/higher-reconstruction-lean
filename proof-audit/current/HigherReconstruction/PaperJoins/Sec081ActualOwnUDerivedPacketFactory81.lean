import HigherReconstruction.PaperJoins.Sec081ActualOwnUDerivedPacket81

/-! Construct the C packet at the exact A from the independently reviewed
standard actual derived-category realization, actual chosen Kar tilting,
literal affine Cech comparisons, and standard affine derived adjunctions.
All QC inclusions and target identities are constructed, not assumed. -/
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
open HROriginalKMSixCompletedContraction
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
variable (c i : K) (hi : i^2 = -1)
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable (η₀ : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) U U₀)
variable (A : NativeOwnUPullbacksForCor85 c i hi η₀)

def nativeOwnUDerivedFromActualReads81
    {D₀ D₁ D₂ : Type v} [Category.{w} D₀] [Category.{w} D₁] [Category.{w} D₂]
    [HasZeroMorphisms D₁] [Preadditive D₂]
    (R₀ : NativeActualSchemeDerivedQCRead81 (independentOldRawScheme K) D₀)
    (R₁ : NativeActualSchemeDerivedQCRead81 (independentOldZeroCartanScheme K) D₁)
    (R₂ : NativeActualSchemeDerivedQCRead81 (publishedCompletedCentralSurface K c i hi) D₂)
    [Functor.Additive R₂.embed] [R₂.embed.ReflectsIsomorphisms]
    (oldTile : Tilts R₀.shift (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit A.old⟩))
    (oldExt : ∀ point : ∀ a,NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U)
      (nativeD5OriginalSixOrderedAtlas K a),
      let P₀ := nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U) point
      let O₀ := nativeD5OriginalSixOrderedAtlas K
      let a₀ := nativeActualContractionGammaHom (nativeD5SixToActualCartan K)
      letI : ∀ s,Algebra (OriginalParameters K)
          (NativeActualCechEndSlot O₀ (nativeD5IndependentOldTransportedBundle K U) s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra a₀ (nativeAtlasFiniteIntersection O₀ s) (nativeD5IndependentOldTransportedBundle K U)
      let r₀ := (P₀.nonemptyRestrictions a₀).asStrict.edges
      ∀ n : ℕ, (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit A.old⟩ ⟶
        (R₀.shift ((n:ℤ)+1)).obj (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit A.old⟩)) ≃
        positive (delta r₀ 0) (fun k => delta r₀ (k+1)) n)
    (Pold : NativeActualAffineDerivedOrdinaryRead81 (independentOldZeroCartanToOld K)
      R₀.degree R₁.degree R₀.shift R₁.shift ⟨U,nativeActualAffineQC_of_pointwiseSplit A.old⟩)
    (Pcen : NativeActualAffineDerivedOrdinaryRead81 (publishedWholeCentralToOldZero K c i hi)
      R₁.degree R₂.degree R₁.shift R₂.shift
      ⟨U₀,nativeActualAffineQC_of_pointwiseSplit
        (nativeActualPointwiseFrames_of_canonicalPullback81 A.Aframes η₀ A.hcZero A.old)⟩)
    (closedPB : NativeClosedScalarPullback81.{u})
    (descent : NativePoneCompatibleRankOneDescent81 K)
    (r : Fin 4)
    (qcPush : NativeClosedDirectImageAffineQC81.{u})
    (comparison : NativeCentralExceptionalPoneAffineCechComparison81 c i hi r R₂.embed R₂.shifts) :
    NativeOwnUDerivedForCor85 c i hi η₀ A := by
  letI := R₁.qcZero
  letI := R₂.qcZero
  exact {
    DOld := R₀.QC
    oldCat := inferInstance
    embedOld := (Functor.const (literalSixChartScheme K).Modules).obj
      (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit A.old⟩)
    shiftsOld := R₀.shift
    tiltsOld := oldTile
    extOld := oldExt
    Der := D₂
    derCat := inferInstance
    derPreadditive := inferInstance
    embed := R₂.embed
    embedAdd := inferInstance
    embedReflects := inferInstance
    shifts := R₂.shifts
    closedPB := closedPB
    descent := descent
    r := r
    DQ₀ := R₀.QC
    DQ₁ := R₁.QC
    DQ₂ := R₂.QC
    q₀Cat := inferInstance
    q₁Cat := inferInstance
    q₂Cat := inferInstance
    q₁Zero := R₁.qcZero
    q₂Zero := R₂.qcZero
    FQ₀ := R₀.degree
    FQ₁ := R₁.degree
    FQ₂ := R₂.degree
    SQ₀ := R₀.shift
    SQ₁ := R₁.shift
    SQ₂ := R₂.shift
    oldLink := Pold.atCanonical
      ⟨U₀,nativeActualAffineQC_of_pointwiseSplit
        (nativeActualPointwiseFrames_of_canonicalPullback81 A.Aframes η₀ A.hcZero A.old)⟩ η₀ A.hcZero
    centralLink := fun f₀ => Pcen.atCanonical
      (originalCentralActualBundleQC81 c i hi A.V₀ f₀) A.η'₀ A.hcZeroTo
    origin := oldTile.1
    incl := R₂.incl
    inclFaithful := R₂.inclFaithful
    inclZeros := R₂.inclZeros
    degreeRead := R₂.degreeRead
    shiftRead := R₂.shiftRead
    qcPush := qcPush
    comparison := comparison }

#print axioms nativeOwnUDerivedFromActualReads81
end HigherReconstruction.D5ActualAffine
end
