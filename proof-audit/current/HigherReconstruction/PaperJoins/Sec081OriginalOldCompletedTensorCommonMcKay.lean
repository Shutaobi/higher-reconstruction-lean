import HigherReconstruction.PaperJoins.Sec081ActualFiniteCentralEndBasicFromOwnClosedCharsAndNil
import HigherReconstruction.PaperJoins.Sec081ActualSameCentralKappaAndCartanScalarRead
import HigherReconstruction.PaperJoins.Sec081OriginalKarNativeMarkedCharactersAndNilViaActualTensor
import HigherReconstruction.PaperJoins.Sec081OriginalSixClosedCornersOnlyOldCartanMarkedMcKay
import D5ActualOriginalArcEndOnManuscriptCoordinates
import D5ActualOriginalArcEndSurfaceTower
import HigherReconstruction.D5GeoCompletedChartMcKay

/-! The exact old tensor input of SurfaceData, not merely McKay on an
isomorphic completed physical End. The actual first-arc comparison F and its original reads are consumed via the
already verified #2438/#2434 OnCoordinates and same tower. The actual common zero-Cartan eZero and six χ/nil
supply Basic on the old central tensor itself. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5Contact.Formal.Geometry.Cech Time
open HigherReconstruction.D5Contact.Formal.GenericDoubleRoot
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl HigherReconstruction.D5Contact.Formal.Singular
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcGammaTarget HROriginalKMArcEndScalar
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open Moment Moment.Transfer Extending Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction Summands
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg local_ring noeth Disk.Ordered.scalars
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable [IsLocalRing (centralRing K)]
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (f₀ : ∀ a,NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (Kar : NativeActualOriginalKarMarkedChoice U)


theorem originalActualOldCompletedTensorCommonMcKayFromOwnClosedChars81
    [Algebra (Cartan K) (Base K)]
    (mark : algebraMap (Cartan K) (Base K)=Affine.parameter c)
    (aSurf : letI := nativeActualOldCartanEndAlgebra U
      Algebra (Surface c) (Base K⊗[Cartan K]End U))
    (tSurf : letI := nativeActualOldCartanEndAlgebra U
      letI := aSurf
      IsScalarTower (Base K) (Surface c) (Base K⊗[Cartan K]End U))
    (hArc : letI := nativeActualOldCartanEndAlgebra U
      letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
      letI := aSurf
      OnCoordinates c (End U))
    (finiteW : letI := nativeActualOldCartanEndAlgebra U
      letI := aSurf
      Module.Finite (Local.BaseRing c) (Local.BaseRing c⊗[Surface c](Base K⊗[Cartan K]End U)))
    (eZero : letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
      letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
      centralRing K⊗[Ambient K]End U≃ₐ[centralRing K]End V₀)
    (eReads : letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
      letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
      ∀ x : End U,eZero ((1:centralRing K)⊗ₜ[Ambient K]x)=P.actualCentralOrigZeroEndHom f₀ x)
    (finite0 : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀; Module.Finite (centralRing K) (End V₀))
    (χ : letI := nativeActualCentralGlobalEndKAlgebra81 c i hi V₀
      ClosedFibreVertex22→(originalZeroCartanSheafPhysicalFibre81 K c i hi V₀)→ₐ[K]K)
    (labels : ∀ j k,χ j (P.originalZeroCartanFixedKarMarkAtKappa81 Kar f₀ k)=if k=j then 1 else 0)
    (nil : ∀ d,(∀ j,χ j d=0)→IsNilpotent d) :
    letI := nativeActualOldCartanEndAlgebra U
    letI := aSurf
    Restriction.McKay (both c ∘ Kar.actualOrdinaryDiagram.E) := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
  letI := nativeActualCentralGlobalEndKAlgebra81 c i hi V₀
  letI : IsScalarTower (Cartan K) (Ambient K) (End U) :=
    originalWireEndManuscriptAmbientTower i (independentOldRawWireProjection K) U
  letI := aSurf
  letI := tSurf
  letI := finite0
  letI := finiteW
  let H := Kar.actualOrdinaryDiagram
  let E (j : ClosedFibreVertex22) := P.actualCentralOrigZeroEndHom f₀ (H.E j)
  let old (j : ClosedFibreVertex22) := (1:centralRing K)⊗ₜ[Ambient K]H.E j
  have er (j : ClosedFibreVertex22) : eZero (old j)=E j := eReads (H.E j)
  have ide (j : ClosedFibreVertex22) : E j*E j=E j := by
    rw [←er,←map_mul,Algebra.TensorProduct.tmul_mul_tmul,one_mul,H.ortho,if_pos rfl]
  have rlab (j k : ClosedFibreVertex22) : χ j
      (Ideal.Quotient.mk (originalAlgebraClosedScalarIdeal81 (centralRing K) (End V₀)) (E k)) =
      if k=j then 1 else 0 := labels j k
  have bas : Basic E := originalFiniteCentralBasicFromOwnClosedCharacters81 E ide χ rlab nil
  have bOld : Basic old := originalBasicFramePullsBackAlongActualEquiv81 eZero.toRingEquiv old (by
    rw [show eZero.toRingEquiv ∘ old=E from funext er]
    exact bas)
  exact common_mckay c mark hArc H bOld

#print axioms originalActualOldCompletedTensorCommonMcKayFromOwnClosedChars81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
