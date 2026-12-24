import D5ActualPublishedCompletedMarkedDeleteFromNamedDuality
import HigherReconstruction.PaperJoins.Sec081OriginalSectionsThroughFreeProjector
import HigherReconstruction.GGZariski

/-! The published same End push from the named proper zero-duality
donor supplies the exact geometric column and the original off-section
and free-mark assertions needed in the contraction algebra comparison.
No arbitrary q_R or replacement complement is input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.FiniteQuotient.Standard
open HROriginalPublishedIndependentCompleted
open Moment.Transfer
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i^2=-1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable (j : nativeStructureModule (publishedIndependentCompleted K c i hi)⟶T)
variable (p : T⟶nativeStructureModule (publishedIndependentCompleted K c i hi))
variable (split : j≫p=𝟙 _)
variable (D : NativeD5PublishedCompletedExactTraceInputs K c i hi T)
local notation "R₀" => Local.BaseRing c
local notation "a" => nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
local notation "M₀" => NativeD5PublishedCompletedMarkedComplement K c i hi j p split

/- A global linear equivalence remains bijective on every actual
localized off-section chart; discharge this at abstract carriers to
avoid unfolding the original complement module during typeclass search. -/
omit [CharZero K] in
private theorem markedOff_of_linearEquiv81 {X Y : Type u}
    [AddCommGroup X] [Module R₀ X] [AddCommGroup Y] [Module R₀ Y]
    (e : X ≃ₗ[R₀] Y) : Zariski.Off c e.toLinearMap := by
  intro 𝔭 _ _
  constructor
  · apply (Zariski.test_inj 𝔭.primeCompl e.toLinearMap).mpr
    intro x hx
    refine ⟨1,?_⟩
    rw [Submonoid.coe_one,one_smul]
    exact e.injective (hx.trans (map_zero e).symm)
  · apply (Zariski.test_surj 𝔭.primeCompl e.toLinearMap).mpr
    intro y
    obtain ⟨x,hx⟩ := e.surjective y
    refine ⟨1,x,?_⟩
    rw [Submonoid.coe_one,one_smul]
    exact hx

/-- The required off-section assertion is a consequence of the actual
globally bijective End push, itself already derived from genuine
crepant zero duality. The column is the original unit inclusion
followed by the original p, in the actual R×ker Γp coordinates. -/
theorem actualD5PublishedMarkedPushColumnOffAndFreeFromNamedDuality81 :
    letI := nativeActualGlobalEndBaseAlgebra a T
    letI := nativeD5PublishedCompletedComplementModule K c i hi j p split
    let q := nativeD5PublishedCompletedMarkedEndEquiv K c i hi j p split
      (nativeD5PublishedCompletedEndPush_of_named_traceZero K c i hi j p split D)
    ∃ J : (R₀×M₀)→ₗ[R₀]End T,
      (∀ x,q (J x) (1,0)=x) ∧ Zariski.Off c q.toLinearMap ∧
      q (End.of (p≫j))=(C R₀ M₀).e := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalSectionBaseModule a T
  letI := nativeD5PublishedCompletedComplementModule K c i hi j p split
  let F := nativeD5PublishedCompletedMarkedSectionSplit K c i hi j p split
  have qb := nativeD5PublishedCompletedEndPush_of_named_traceZero K c i hi j p split D
  let q := nativeD5PublishedCompletedMarkedEndEquiv K c i hi j p split qb
  let J := (nativeActualOriginalGlobalSectionColumn a p).comp F.coordinates.symm.toLinearMap
  have unit : F.inc (1:R₀)=originalFreeUnitVector81 j :=
    nativeD5PublishedCompletedMarkedSectionSplit_reads_unit K c i hi j p split
  have ev (x : R₀×M₀) : q (J x) (1,0)=x := by
    rw [nativeD5PublishedCompletedMarkedEndEquiv_reads]
    change F.endCoordinates (nativeActualGlobalEndPush a T
      (nativeActualOriginalGlobalSectionColumn a p (F.coordinates.symm x))) (1,0)=x
    rw [F.endCoordinates_free_unit,unit]
    have read (y : NativeActualGlobalSections T) :
        nativeActualGlobalEndPush a T (nativeActualOriginalGlobalSectionColumn a p y)
          (originalFreeUnitVector81 j) = y :=
      nativeActualOriginalGlobalSectionColumn_reads a p j split y
    rw [read (F.coordinates.symm x),F.coordinates.apply_symm_apply]
  have off : Zariski.Off c q.toLinearMap :=
    markedOff_of_linearEquiv81 K c q.toLinearEquiv
  exact ⟨J,ev,off,nativeD5PublishedCompletedMarkedEndEquiv_free K c i hi j p split qb⟩

#print axioms actualD5PublishedMarkedPushColumnOffAndFreeFromNamedDuality81
end HigherReconstruction.D5ActualAffine
end
