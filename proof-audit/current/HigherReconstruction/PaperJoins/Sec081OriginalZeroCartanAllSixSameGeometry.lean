import HigherReconstruction.PaperJoins.Sec081ActualZeroCartanGammaNonprojectiveAndFreeRankOneOnSamePull
import HigherReconstruction.PaperJoins.Sec081ActualSameCentralKappaAndCartanScalarRead
import HigherReconstruction.PaperJoins.Sec081SameActualCanonicalClosedDeletionNonzero
import HigherReconstruction.PaperJoins.Sec081OriginalKarNativeMarkedCharactersAndNilViaActualTensor
import HigherReconstruction.PaperJoins.Sec081OriginalSixClosedCornersOnlyOldCartanMarkedMcKay

/-! Eliminate the remaining χ₀ and nil₀ hypotheses at the actual
zero-Cartan End fibre in Sec081OriginalSixClosedCornersOnlyOldCartanMarkedMcKay.
The tensor equivalence is the actual eZero from the genuine same
pullback path; its old read is supplied by the exact named comparison,
not a freely chosen ring isomorphism. The actual nonprojective Γ
detector supplies the same canonical deletion, which forces all
old labels through the original centre. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open Moment Moment.Transfer Extending Moment.Transfer.GeometryMap.Reduction
open scoped TensorProduct
universe u v w
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 260000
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

theorem originalZeroCartanActualAllSixCharactersAndJointNilFromOriginalGeometry81
    (e : letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
      letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
      R⊗[Ambient K]End U≃ₐ[R]End V₀)
    (eReads : letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
      letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
      ∀ x : End U,e ((1:R)⊗ₜ[Ambient K]x)=P.actualCentralOrigZeroEndHom f₀ x)
    {N : Type u} [AddCommGroup N] [Module R N] [Module.IsReflexive R N]
    (l : N→ₗ[R]R) (v : N) (lv : l v=1)
    (φ : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
      End V₀≃ₐ[R](Module.End R N)ᵐᵒᵖ)
    (free : φ (P.actualCentralOrigZeroMark f₀ Kar.unit Kar.projection)=MulOpposite.op (originalMarkedRankOneOp81 l v))
    (finiteEnd : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
      Module.Finite R (End V₀))
    {D : Type v} [Category.{w} D] [Preadditive D]
    (embed : (Y).Modules⥤D) [Functor.Additive embed] [embed.ReflectsIsomorphisms]
    (S : ℤ→D⥤D) (detect : Detects S (embed.obj V₀))
    (closedPB : NativeClosedScalarPullback81.{u})
    (descent : NativePoneCompatibleRankOneDescent81 K)
    (r : Fin 4)
    (comparison : NativeCentralExceptionalPoneAffineCechComparison81 c i hi r embed S) :
    letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
    letI := nativeActualCentralGlobalEndKAlgebra81 c i hi V₀
    ∃ χ₀ : ClosedFibreVertex22→(originalZeroCartanSheafPhysicalFibre81 K c i hi V₀)→ₐ[K]K,
      (∀ j k, χ₀ j (P.originalZeroCartanFixedKarMarkAtKappa81 Kar f₀ k)=if k=j then 1 else 0) ∧
      ∀ d, (∀ j,χ₀ j d=0)→IsNilpotent d := by
  let a := nativeD5PublishedCentralGamma K c i hi
  letI := nativeActualGlobalEndBaseAlgebra a V₀
  letI := nativeActualGlobalSectionBaseModule a V₀
  letI := nativeActualCentralGlobalEndKAlgebra81 c i hi V₀
  letI : IsScalarTower K R (End V₀) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
  letI := nativeActualOldCartanEndAlgebra U
  letI := nativeActualCartanAtOriginAlgebra81 K
  letI := finiteEnd
  let H := Kar.actualOrdinaryDiagram
  let E := e ((1:R)⊗ₜ[Ambient K] H.E none)
  have eMark : E=P.actualCentralOrigZeroMark f₀ Kar.unit Kar.projection := by
    change e ((1:R)⊗ₜ[Ambient K] H.E none)=_
    rw [eReads,Kar.actualOrdinaryDiagram_reads_free]
    exact (nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral).originalEndThroughActualCoverHom_mark
      P.asCechComparison.same P.asCechComparison.first (nativeD5PublishedCentralCechFaces K c i hi V₀ f₀)
      a (nativeD5PublishedCentralOrderedAtlas_cover K c i hi) (nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ f₀)
      Kar.unit Kar.projection
  have idemOld : H.E none*H.E none=H.E none := by rw [H.ortho,if_pos rfl]
  have idem : E*E=E := by
    change e ((1:R)⊗ₜ[Ambient K]H.E none)*e ((1:R)⊗ₜ[Ambient K]H.E none)=_
    rw [←map_mul,Algebra.TensorProduct.tmul_mul_tmul,one_mul,idemOld]
  obtain ⟨ℓ,z,hlz,hq,markq,np⟩ := P.originalZeroCartanActualGammaNonprojectiveWithFreeRankOne81 f₀ Kar
    l v lv φ free finiteEnd embed S detect closedPB descent r comparison
  let qΓ := AlgEquiv.ofBijective (nativeActualGlobalEndPush a V₀) hq
  have mark : qΓ E=originalMarkedRankOneOp81 ℓ z := (congrArg qΓ eMark).trans markq
  let π := Ideal.Quotient.mk (originalAlgebraClosedScalarIdeal81 R (End V₀))
  letI : Nontrivial (DeleteAt (π E)) := nativeSameActualCompletedCanonicalDeletionNonzero81 (K:=K)
    E idem qΓ ℓ z mark np
  let q := Extending.out K (π E)
  have f : q (π E)=0 := (canonical K ((map_mul π E E).symm.trans (congrArg π idem))).kills
  let res := nativeActualCentralSameKappaResidueAlg81 c
  have origin := nativeActualCartanAtOrigin_reads81 (K:=K)
  have originRead := nativeActualSameOldCartanOriginReadOnSameCentralTensor81 c i hi V₀ U e
  obtain ⟨χ,labels,nil⟩ := nativeCompleteOldCartanCharactersAndNilFromDeletion81
    e res H Kar.actualOrdinaryDiagram_universal origin originRead q f qΓ ℓ z hlz mark
  refine ⟨χ,?_ ,?_⟩
  · intro j k
    change χ j (π (P.actualCentralOrigZeroEndHom f₀ (H.E k)))=_
    rw [←eReads]
    exact labels j k
  · intro d hd
    exact ⟨25,nil d hd⟩

#print axioms originalZeroCartanActualAllSixCharactersAndJointNilFromOriginalGeometry81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
