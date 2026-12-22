import HROriginalKMClosedNormalizationCechActualCochain

/-! In each original reduced chart, the actual normalization
branch reads are jointly faithful. On the original unreduced
chart, their simultaneous kernel is therefore nilpotent. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMClosedSixthMixedLaurent
universe u
variable (K : Type u) [Field K]

private theorem closedVReferenceInvert_injective_local : Function.Injective (closedVReferenceInvert K) := by
  have h : (closedVReferenceInvert K).comp (closedVReferenceInvert K) = RingHom.id (ClosedVReferenceTorus K) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial K))
    apply Polynomial.ringHom_ext
    · intro a
      change closedVReferenceInvert K (closedVReferenceInvert K (closedVReferenceRead K (Polynomial.C a))) =
        closedVReferenceRead K (Polynomial.C a)
      rw [closedVReferenceInvert_scalar, closedVReferenceInvert_scalar]
    · change closedVReferenceInvert K (closedVReferenceInvert K (closedVReferenceCoord K)) = closedVReferenceCoord K
      rw [closedVReferenceInvert_coord, closedVReferenceInvert_inv]
  intro x y hxy
  exact (DFunLike.congr_fun h x).symm.trans ((congrArg (closedVReferenceInvert K) hxy).trans (DFunLike.congr_fun h y))

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualNormalizationKernelChartRing (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

private theorem originalPoly_isNilpotent_of_reduced_zero (r : Fin 5) (P : ClosedVPivotPoly K)
    (h : closedVActualReducedRead K c i hi r P = 0) : IsNilpotent (closedVActualPolynomialRead K c i hi r P) :=
  Ideal.Quotient.eq_zero_iff_mem.mp h

theorem closedVOuterNormalization_kernel_nil (r : Fin 5) (hr : r=0 ∨ r=4)
    (f : ClosedVField K c i hi r →+* Polynomial K)
    (hf : ∀ P, f (closedVActualPolynomialRead K c i hi r P) = closedVAxisRead K (closedVOuterKilledAxis r) 0 P)
    (x : ClosedVField K c i hi r) (hA : f x = 0) (hT : closedFirstRatioFromV K c i hi r x = 0) : IsNilpotent x := by
  obtain ⟨P,rfl⟩ := closedVActualPolynomialRead_surjective K c i hi r x
  obtain ⟨E,hE⟩ := closedVActualReducedOuterSections K r c i hi hr
  apply originalPoly_isNilpotent_of_reduced_zero K c i hi r P
  apply E.injective
  rw [hE,E.map_zero,←hf]
  have hT' := (closedFirstRatioFromV_poly K c i hi r P).symm.trans hT
  have hT₀ := closedVReferenceInvert_injective_local K (hT'.trans (map_zero (closedVReferenceInvert K)).symm)
  exact Prod.ext hA hT₀

theorem closedVOriginNormalization_kernel_nil
    (x : ClosedVField K c i hi 1)
    (hA : closedVActualRightBranch K c i hi 0 x = 0) (hB : closedVActualLeftBranch K c i hi 1 x = 0)
    (hT : closedFirstRatioFromV K c i hi 1 x = 0) : IsNilpotent x := by
  obtain ⟨P,rfl⟩ := closedVActualPolynomialRead_surjective K c i hi 1 x
  obtain ⟨E,hinj,hE,_⟩ := closedVActualReducedOriginNodeSections K c i hi
  apply originalPoly_isNilpotent_of_reduced_zero K c i hi 1 P
  apply hinj
  rw [hE,E.map_zero]
  have hA' : closedVAxisRead K true 0 P = 0 :=
    (closedVActualBranchRead_poly K c i hi 1 (closedVAxisRead K true 0) (closedVRightAxis_kills K 0) P).symm.trans hA
  have hB' : closedVAxisRead K false 0 P = 0 :=
    (closedVActualBranchRead_poly K c i hi 1 (closedVAxisRead K false 0) (closedVLeftAxis_kills K 1) P).symm.trans hB
  have hT' := (closedFirstRatioFromV_poly K c i hi 1 P).symm.trans hT
  have hT₀ := closedVReferenceInvert_injective_local K (hT'.trans (map_zero (closedVReferenceInvert K)).symm)
  exact Prod.ext (Prod.ext hA' hB') hT₀

theorem closedVNodalNormalization_kernel_nil (j : Bool)
    (f₀ f₁ f₂ : ClosedVField K c i hi (closedVParallelNodeIndex j) →+* Polynomial K)
    (h₀ : ∀ P, f₀ (closedVActualPolynomialRead K c i hi (closedVParallelNodeIndex j) P) = closedVAxisRead K (!j) 0 P)
    (h₁ : ∀ P, f₁ (closedVActualPolynomialRead K c i hi (closedVParallelNodeIndex j) P) = closedVAxisRead K j 0 P)
    (h₂ : ∀ P, f₂ (closedVActualPolynomialRead K c i hi (closedVParallelNodeIndex j) P) = closedVAxisRead K j 1 P)
    (x : ClosedVField K c i hi (closedVParallelNodeIndex j))
    (hx₀ : f₀ x=0) (hx₁ : f₁ x=0) (hx₂ : f₂ x=0) : IsNilpotent x := by
  obtain ⟨P,rfl⟩ := closedVActualPolynomialRead_surjective K c i hi (closedVParallelNodeIndex j) x
  apply originalPoly_isNilpotent_of_reduced_zero K c i hi (closedVParallelNodeIndex j) P
  apply closedVActualReducedNodalSections_injective K c i hi j
  rw [closedVActualReducedNodalSections_read, map_zero]
  exact Prod.ext ((h₀ P).symm.trans hx₀) (Prod.ext ((h₁ P).symm.trans hx₁) ((h₂ P).symm.trans hx₂))

#print axioms closedVOuterNormalization_kernel_nil
#print axioms closedVOriginNormalization_kernel_nil
#print axioms closedVNodalNormalization_kernel_nil
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
