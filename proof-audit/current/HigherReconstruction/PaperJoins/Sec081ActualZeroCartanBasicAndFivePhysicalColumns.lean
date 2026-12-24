import HigherReconstruction.PaperJoins.Sec081ActualFiniteCentralEndBasicFromOwnClosedCharsAndNil
import HigherReconstruction.PaperJoins.Sec081OriginalCentralClassificationOwnProjectorRanges
import HigherReconstruction.PaperJoins.Sec081OriginalGammaRankOneMarkAndFiniteFromSameOppositeMcKayEnd
import HigherReconstruction.PaperJoins.Sec081ActualZeroCartanGammaNonprojectiveAndFreeRankOneOnSamePull
import HigherReconstruction.PaperJoins.Sec081OriginalSixClosedCornersOnlyOldCartanMarkedMcKay
import HigherReconstruction.PaperJoins.Sec081ActualSameCentralKappaAndCartanScalarRead
import HigherReconstruction.PaperJoins.Sec081OriginalKarNativeMarkedCharactersAndNilViaActualTensor

/-! One actual old central tensor and its own zero-Cartan physical End
supply both the basic input and the five actual central MCM columns.
The input χ is exactly the six-character/joint-nil result from the
actual completed canonical deletion, not a new arbitrary representation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open Moment Moment.Transfer Extending Moment.Transfer.GeometryMap.Reduction
open FiniteQuotient.Standard Fibre.McKay Summands
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 230000
attribute [local instance] centralAlg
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
local notation "Y" => publishedCompletedCentralSurface K c i hi
local notation "R" => centralRing K
local notation "a" => nativeD5PublishedCentralGamma K c i hi
local notation "V₅" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Moment.V

theorem originalActualZeroCartanBasicAndFiveClassifiedPhysicalColumns81
    (e : letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
      letI := nativeActualGlobalEndBaseAlgebra a V₀
      R⊗[Ambient K]End U≃ₐ[R]End V₀)
    (eReads : letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
      letI := nativeActualGlobalEndBaseAlgebra a V₀
      ∀ x : End U,e ((1:R)⊗ₜ[Ambient K]x)=P.actualCentralOrigZeroEndHom f₀ x)
    {N : Type u} [AddCommGroup N] [Module R N] [Module.IsReflexive R N]
    (l : N→ₗ[R]R) (v : N) (lv : l v=1)
    (φ : letI := nativeActualGlobalEndBaseAlgebra a V₀
      End V₀≃ₐ[R](Module.End R N)ᵐᵒᵖ)
    (free : φ (P.actualCentralOrigZeroMark f₀ Kar.unit Kar.projection)=MulOpposite.op (originalMarkedRankOneOp81 l v))
    (finiteEnd : letI := nativeActualGlobalEndBaseAlgebra a V₀; Module.Finite R (End V₀))
    (S : V₅→Type u) [∀ j,AddCommGroup (S j)] [∀ j,Module R (S j)] (std : Classification R S)
    (χ : letI := nativeActualCentralGlobalEndKAlgebra81 c i hi V₀
      ClosedFibreVertex22→(originalZeroCartanSheafPhysicalFibre81 K c i hi V₀)→ₐ[K]K)
    (labels : ∀ j k,χ j (P.originalZeroCartanFixedKarMarkAtKappa81 Kar f₀ k)=if k=j then 1 else 0)
    (nil : ∀ d,(∀ j,χ j d=0)→IsNilpotent d) :
    letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
    letI := nativeActualOldCartanEndAlgebra U
    letI := nativeActualGlobalEndBaseAlgebra a V₀
    letI := nativeActualGlobalSectionBaseModule a V₀
    Basic (fun j => (1:R)⊗ₜ[Ambient K]Kar.actualOrdinaryDiagram.E j) ∧
    Classification R (fun j : V₅ => LinearMap.range
      (nativeActualGlobalEndPush a V₀ (P.actualCentralOrigZeroEndHom f₀ (Kar.actualOrdinaryDiagram.E (some j))))) := by
  letI := nativeActualGlobalEndBaseAlgebra a V₀
  letI := nativeActualGlobalSectionBaseModule a V₀
  letI := nativeActualCentralGlobalEndKAlgebra81 c i hi V₀
  letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
  letI := nativeActualOldCartanEndAlgebra U
  letI := finiteEnd
  let H := Kar.actualOrdinaryDiagram
  let ES (j : ClosedFibreVertex22) := P.actualCentralOrigZeroEndHom f₀ (H.E j)
  let old (j : ClosedFibreVertex22) := (1:R)⊗ₜ[Ambient K]H.E j
  have he (j : ClosedFibreVertex22) : e (old j)=ES j := eReads _
  have idem (j : ClosedFibreVertex22) : ES j*ES j=ES j := by
    rw [←he,←map_mul,Algebra.TensorProduct.tmul_mul_tmul,one_mul,H.ortho,if_pos rfl]
  have rlabels (j k : ClosedFibreVertex22) : χ j
      (Ideal.Quotient.mk (originalAlgebraClosedScalarIdeal81 R (End V₀)) (ES k)) =
      if k=j then 1 else 0 := labels j k
  have bas : Basic ES := originalFiniteCentralBasicFromOwnClosedCharacters81 ES idem χ rlabels nil
  have bOld : Basic old := originalBasicFramePullsBackAlongActualEquiv81 e.toRingEquiv old (by
    have eq : e.toRingEquiv ∘ old=ES := funext he
    rw [eq]
    exact bas)
  let J := originalAlgebraClosedScalarIdeal81 R (End V₀)
  let π := Ideal.Quotient.mk J
  let η := nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral
  have hmark : ES none=P.actualCentralOrigZeroMark f₀ Kar.unit Kar.projection := by
    change P.actualCentralOrigZeroEndHom f₀ (H.E none)=_
    rw [Kar.actualOrdinaryDiagram_reads_free]
    exact η.originalEndThroughActualCoverHom_mark
      P.asCechComparison.same P.asCechComparison.first (nativeD5PublishedCentralCechFaces K c i hi V₀ f₀)
      a (nativeD5PublishedCentralOrderedAtlas_cover K c i hi) (nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ f₀)
      Kar.unit Kar.projection
  let j0 := η.pulledUnitInclusion Kar.unit
  obtain ⟨p0,hs,m⟩ := P.originalZeroCartanActualFreeSplitReadsSameMark81 f₀ Kar
  have mm : φ (End.of (p0≫j0))=MulOpposite.op (originalMarkedRankOneOp81 l v) :=
    (congrArg φ m).trans free
  obtain ⟨E,_,_,hq⟩ := originalCentralGammaForOppositeMarkedMcKay81 a p0 j0 hs l v lv φ mm
  obtain ⟨ℓ,hℓ,_,hq0,hfin⟩ := originalActualGammaNaturalRankOneAndFiniteFromSameMarkedOpposite81
    a j0 p0 hs l v lv φ mm finiteEnd
  letI := hfin
  let q := AlgEquiv.ofBijective (nativeActualGlobalEndPush a V₀) hq
  have bW : Basic (fun j => q (ES j)) := originalBasicFramePullsBackAlongActualEquiv81
    q.symm.toRingEquiv (fun j => q (ES j)) (by
      have eq : q.symm.toRingEquiv ∘ (fun j => q (ES j))=ES := funext fun j => q.symm_apply_apply _
      rw [eq]
      exact bas)
  let ξ (j : ClosedFibreVertex22) : Module.End R (NativeActualGlobalSections V₀)→+*K :=
    (χ j).toRingHom.comp (π.comp q.symm.toRingHom)
  have r (j k : ClosedFibreVertex22) : ξ j (q (ES k))=if j=k then 1 else 0 := by
    change χ j (π (q.symm (q (ES k))))=_
    rw [q.symm_apply_apply]
    have h := labels j k
    change χ j (π (ES k))=if k=j then 1 else 0 at h
    simpa only [eq_comm] using h
  have rankRead (w : NativeActualGlobalSections V₀) : q (ES none) w=ℓ w • originalFreeUnitVector81 j0 := by
    rw [hmark,←m]
    exact DFunLike.congr_fun hq0 w
  exact ⟨bOld,originalActualCentralClassificationFromOwnPhysicalMarkedEnds81 E
    (fun j => q (ES j)) bW ξ r _ ℓ hℓ rankRead S std⟩

#print axioms originalActualZeroCartanBasicAndFiveClassifiedPhysicalColumns81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
