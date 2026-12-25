import HigherReconstruction.PaperJoins.Sec081ActualOwnPullbacksSamePFrames81
import HigherReconstruction.PaperJoins.Sec081ActualGDCollapseFromOwnAugmented
import HigherReconstruction.PaperJoins.Sec081ActualOwnUDerivedPacket81

/-! Reassemble the actual original geometric witness input from the
same chosen pullbacks, original genuine derived realization, and
separately named proper-coherent/duality facts. No original G premise.
The actual augmented completed row and actual degree-zero trace reads
are produced internally. Shared McKay reference Sref is chosen once
from ordinary central type-D5 classification (complex-paper scope);
it is not the actual marked complement or its desired result. -/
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
variable {K : Type u} [Field K] [CharZero K]
variable [IsLocalRing (centralRing K)]
variable (c i : K) (hi : i^2 = -1)
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable (η₀ : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) U U₀)



namespace NativeOwnUPullbacksForCor85
variable {c i hi η₀}
variable (A : NativeOwnUPullbacksForCor85 c i hi η₀)

-- The C lane's stable API is indexed by precisely A, not an arbitrary G.
variable (C : NativeOwnUDerivedForCor85 c i hi η₀ A)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3900000 in
set_option synthInstance.maxHeartbeats 450000 in
def assembleNativeOwnUCentralGD81
    (tag0316 : AdicCompletionNoetherian0316.{u})
    (finiteEnd : letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) (nativeD5PublishedBundleAsNative K c i hi A.T)
      Module.Finite (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi A.T)))
    (selfDual : ∀ point : ∀ s,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi A.T)
          ((nativeD5CompletedSixOrderedAtlas K c i hi) s),
      nativeActualOriginalAugmentedRow (nativeD5CompletedSixLocalizedFaces K c i hi
        (nativeD5PublishedBundleAsNative K c i hi A.T) point)
        (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) →
      letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) (nativeD5PublishedBundleAsNative K c i hi A.T)
      Nonempty (End (nativeD5PublishedBundleAsNative K c i hi A.T) ≃ₗ[Local.BaseRing c]
        Module.Dual (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi A.T))))
    (extVanish : ∀ point : ∀ s,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi A.T)
          ((nativeD5CompletedSixOrderedAtlas K c i hi) s),
      nativeActualOriginalAugmentedRow (nativeD5CompletedSixLocalizedFaces K c i hi
        (nativeD5PublishedBundleAsNative K c i hi A.T) point)
        (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) →
      letI : IsNoetherianRing (Local.BaseRing c) := actualD5CompletedTarget_noetherian_of_tag0316 c tag0316
      letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) (nativeD5PublishedBundleAsNative K c i hi A.T)
      letI := finiteEnd
      ∀ n : ℕ, Subsingleton (Depth.Trace.cochain (Local.BaseRing c) n (End (nativeD5PublishedBundleAsNative K c i hi A.T))))
    (centralTop : IsIso (publishedCompletedCentralSurface_toCentral K c i hi).appTop)
    (finite0 : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) A.V₀
      Module.Finite (centralRing K) (End A.V₀))
    (selfDual0 : ∀ point : ∀ a,NativeActualTPointwiseSplit A.V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a),
      nativeActualOriginalAugmentedRow (nativeD5PublishedCentralCechFaces K c i hi A.V₀ point)
        (nativeD5PublishedCentralGamma K c i hi) →
      letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) A.V₀
      Nonempty (End A.V₀ ≃ₗ[centralRing K] Module.Dual (centralRing K) (End A.V₀)))
    (Sref : Moment.V→Type u) [addSref : ∀ j,AddCommGroup (Sref j)]
    [modSref : ∀ j,Module (centralRing K) (Sref j)]
    (std : Classification (centralRing K) Sref) :
    NativeOwnUCentralGDInputsForCor85 c i hi η₀ := by
  letI := C.oldCat
  letI := C.derCat
  letI := C.derPreadditive
  letI := C.embedAdd
  letI := C.embedReflects
  letI := C.q₀Cat
  letI := C.q₁Cat
  letI := C.q₂Cat
  letI := C.q₁Zero
  letI := C.q₂Zero
  letI := C.inclFaithful
  letI := C.inclZeros
  let Tnative := nativeD5PublishedBundleAsNative K c i hi A.T
  let a := nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)
  let b := nativeD5PublishedCentralGamma K c i hi
  let row (point : ∀ s, NativeActualTPointwiseSplit Tnative ((nativeD5CompletedSixOrderedAtlas K c i hi) s)) :=
    A.ownNativeCompletedAugmentedFromOldTilt81 C.embedOld C.shiftsOld C.tiltsOld C.extOld point
  refine {
    T₁ := A.T₁
    T := A.T
    V₀ := A.V₀
    Vt := A.Vt
    η₁ := A.η₁
    η₂ := A.η₂
    aff₁ := A.aff₁
    aff₂ := A.aff₂
    Awin := A.Awin
    η'₀ := A.η'₀
    η't := A.η't
    aw₀ := A.aw₀
    aw'₀ := A.aw'₀
    awt := A.awt
    aw't := A.aw't
    hc₁ := A.hc₁
    hc₂ := A.hc₂
    hcZero := A.hcZero
    hcZeroTo := A.hcZeroTo
    hcTime := A.hcTime
    Aframes := A.Aframes
    old := A.old
    DOld := C.DOld
    oldCat := C.oldCat
    embedOld := C.embedOld
    shiftsOld := C.shiftsOld
    tiltsOld := C.tiltsOld
    extOld := C.extOld
    tag0316 := tag0316
    finiteEnd := finiteEnd
    traceZero := ?_
    posGD := ?_
    scalarCentral := nativeD5PublishedCentralScalarFromTop81 K c i hi centralTop
    centralZeroGD := ?_
    finite0 := finite0
    Der := C.Der
    derCat := C.derCat
    derPreadditive := C.derPreadditive
    embed := C.embed
    embedAdd := C.embedAdd
    embedReflects := C.embedReflects
    shifts := C.shifts
    closedPB := C.closedPB
    descent := C.descent
    r := C.r
    DQ₀ := C.DQ₀
    DQ₁ := C.DQ₁
    DQ₂ := C.DQ₂
    q₀Cat := C.q₀Cat
    q₁Cat := C.q₁Cat
    q₂Cat := C.q₂Cat
    q₁Zero := C.q₁Zero
    q₂Zero := C.q₂Zero
    FQ₀ := C.FQ₀
    FQ₁ := C.FQ₁
    FQ₂ := C.FQ₂
    SQ₀ := C.SQ₀
    SQ₁ := C.SQ₁
    SQ₂ := C.SQ₂
    oldLink := C.oldLink
    centralLink := C.centralLink
    origin := C.origin
    incl := C.incl
    inclFaithful := C.inclFaithful
    inclZeros := C.inclZeros
    degreeRead := C.degreeRead
    shiftRead := C.shiftRead
    qcPush := C.qcPush
    comparison := C.comparison
    Sref := Sref
    addSref := addSref
    modSref := modSref
    std := std }
  · intro point
    let Q := nativeD5CompletedSixLocalizedFaces K c i hi Tnative point
    exact Q.actualTraceZeroFromSelfDual81 a
      (nativeD5CompletedSixOrderedAtlas_cover K c i hi)
      (nativeD5CompletedSixCechZeroOverlap K c i hi Tnative point)
      (selfDual point (row point))
  · intro point
    letI : IsNoetherianRing (Local.BaseRing c) := actualD5CompletedTarget_noetherian_of_tag0316 c tag0316
    let Q := nativeD5CompletedSixLocalizedFaces K c i hi Tnative point
    exact Q.actualPositiveGDFromAcyclicExtVanish81 a finiteEnd
      (nativeActualSignedEndPositiveExactFromAugmented81 Q a (row point))
      (extVanish point (row point))
  · intro point r₀
    let Q := nativeD5PublishedCentralCechFaces K c i hi A.V₀ point
    exact Q.actualTraceZeroFromSelfDual81 b
      (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
      (nativeD5PublishedCentralCechZeroOverlap K c i hi A.V₀ point)
      (selfDual0 point r₀)

#print axioms assembleNativeOwnUCentralGD81
end NativeOwnUPullbacksForCor85
end HigherReconstruction.D5ActualAffine
end
