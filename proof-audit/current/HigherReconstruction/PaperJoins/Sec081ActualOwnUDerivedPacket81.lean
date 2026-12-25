import HigherReconstruction.PaperJoins.Sec081NativeOwnUCentralGDInputsForCor85
import HigherReconstruction.PaperJoins.Sec081ActualOwnPullbacksSamePFrames81
import HigherReconstruction.PaperJoins.Sec081ActualAffineDerivedCanonicalTarget81
import HigherReconstruction.PaperJoins.Sec081ActualDerivedQCSubcategory81

/-! Outputs of the derived categorical lane at one exact A. This is
a record of derived fields for the checked consumer, NOT a permitted
unreviewed external literature theorem. Its constructive factory is
separate, from actual D(O_X), cohomology and exact standard comparisons. -/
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

structure NativeOwnUDerivedForCor85 where
  DOld : Type v
  [oldCat : Category.{w} DOld]
  embedOld : (literalSixChartScheme K).Modules ⥤ DOld
  shiftsOld : ℤ → DOld ⥤ DOld
  tiltsOld : Tilts shiftsOld (embedOld.obj (nativeD5IndependentOldTransportedBundle K U))
  extOld : ∀ point : ∀ a,NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U)
      (nativeD5OriginalSixOrderedAtlas K a),
    let P₀ := nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U) point
    let O₀ := nativeD5OriginalSixOrderedAtlas K
    let a₀ := nativeActualContractionGammaHom (nativeD5SixToActualCartan K)
    letI : ∀ s,Algebra (OriginalParameters K)
        (NativeActualCechEndSlot O₀ (nativeD5IndependentOldTransportedBundle K U) s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra a₀ (nativeAtlasFiniteIntersection O₀ s) (nativeD5IndependentOldTransportedBundle K U)
    let r₀ := (P₀.nonemptyRestrictions a₀).asStrict.edges
    ∀ n : ℕ, (embedOld.obj (nativeD5IndependentOldTransportedBundle K U) ⟶
      (shiftsOld ((n:ℤ)+1)).obj (embedOld.obj (nativeD5IndependentOldTransportedBundle K U))) ≃
      positive (delta r₀ 0) (fun k => delta r₀ (k+1)) n
  Der : Type v
  [derCat : Category.{w} Der]
  [derPreadditive : Preadditive Der]
  embed : (publishedCompletedCentralSurface K c i hi).Modules ⥤ Der
  [embedAdd : Functor.Additive embed]
  [embedReflects : embed.ReflectsIsomorphisms]
  shifts : ℤ → Der ⥤ Der
  closedPB : NativeClosedScalarPullback81.{u}
  descent : NativePoneCompatibleRankOneDescent81 K
  r : Fin 4
  DQ₀ : Type v
  DQ₁ : Type v
  DQ₂ : Type v
  [q₀Cat : Category.{w} DQ₀]
  [q₁Cat : Category.{w} DQ₁]
  [q₂Cat : Category.{w} DQ₂]
  [q₁Zero : HasZeroMorphisms DQ₁]
  [q₂Zero : HasZeroMorphisms DQ₂]
  FQ₀ : NativeActualQCModules (independentOldRawScheme K) ⥤ DQ₀
  FQ₁ : NativeActualQCModules (independentOldZeroCartanScheme K) ⥤ DQ₁
  FQ₂ : NativeActualQCModules (publishedCompletedCentralSurface K c i hi) ⥤ DQ₂
  SQ₀ : ℤ → DQ₀ ⥤ DQ₀
  SQ₁ : ℤ → DQ₁ ⥤ DQ₁
  SQ₂ : ℤ → DQ₂ ⥤ DQ₂
  oldLink : NativeActualQCAdjacentDerivedData81 (independentOldZeroCartanToOld K)
    FQ₀ FQ₁ SQ₀ SQ₁
    ⟨U,nativeActualAffineQC_of_pointwiseSplit A.old⟩
    ⟨U₀,nativeActualAffineQC_of_pointwiseSplit
      (nativeActualPointwiseFrames_of_canonicalPullback81 A.Aframes η₀ A.hcZero A.old)⟩ η₀
  centralLink : ∀ f₀ : ∀ a,NativeActualTPointwiseSplit A.V₀
      (nativeD5PublishedCentralOrderedAtlas K c i hi a),
    NativeActualQCAdjacentDerivedData81 (publishedWholeCentralToOldZero K c i hi)
      FQ₁ FQ₂ SQ₁ SQ₂
      ⟨U₀,nativeActualAffineQC_of_pointwiseSplit
        (nativeActualPointwiseFrames_of_canonicalPullback81 A.Aframes η₀ A.hcZero A.old)⟩
      (originalCentralActualBundleQC81 c i hi A.V₀ f₀) A.η'₀
  origin : Detects SQ₀ (FQ₀.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit A.old⟩)
  incl : DQ₂ ⥤ Der
  [inclFaithful : incl.Faithful]
  [inclZeros : incl.PreservesZeroMorphisms]
  degreeRead : FQ₂ ⋙ incl ≅ (nativeActualAffineQC (publishedCompletedCentralSurface K c i hi)).ι ⋙ embed
  shiftRead : ∀ n, SQ₂ n ⋙ incl ≅ incl ⋙ shifts n
  qcPush : NativeClosedDirectImageAffineQC81.{u}
  comparison : NativeCentralExceptionalPoneAffineCechComparison81 c i hi r embed shifts

#print axioms NativeOwnUDerivedForCor85.mk
end HigherReconstruction.D5ActualAffine
end
