import HROriginalKMClosedVActualReduction
import HROriginalKMClosedVReducedSeparatedTorus

/-! Actual reduced sections on V₀,V₁,V₄ are the product of the
original axis part and the one true v-torus. Both projections
read the polynomial quotient representatives of the actual
closed-fibre reduction. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (r : Fin 5)

theorem closedVActualReducedSeparatedSections (hr : r=0 ∨ r=1 ∨ r=4) :
    ∃ E : ClosedVActualReduced K c i hi r ≃+*
        (ClosedVPivotPoly K ⧸ Ideal.span {closedVReducedAxisPart K r}) × ClosedVReferenceTorus K,
      ∀ P, E (closedVActualReducedRead K c i hi r P) =
        (Ideal.Quotient.mk _ P, closedVToTorusPoly K r P) := by
  obtain ⟨e,he⟩ := closedVReducedSeparatedBranch_sections K r hr
  let T := closedVReducedSeparatedTorusEquiv K r hr
  let A := ClosedVPivotPoly K ⧸ Ideal.span {closedVReducedAxisPart K r}
  refine ⟨(closedVActualReducedEquiv K c i hi r).symm.trans
    (e.trans (RingEquiv.prodCongr (RingEquiv.refl A) T)), ?_⟩
  intro P
  have h₀ : (closedVActualReducedEquiv K c i hi r).symm (closedVActualReducedRead K c i hi r P) =
      Ideal.Quotient.mk _ P := by
    have h := closedVActualReducedEquiv_reads K c i hi r P
    change closedVActualReducedEquiv K c i hi r (Ideal.Quotient.mk _ P) = closedVActualReducedRead K c i hi r P at h
    rw [← h, RingEquiv.symm_apply_apply]
  change ((RingEquiv.refl A).prodCongr T)
    (e ((closedVActualReducedEquiv K c i hi r).symm (closedVActualReducedRead K c i hi r P))) = _
  rw [h₀,he]
  exact Prod.ext rfl (closedVReducedSeparatedTorusEquiv_read K r hr P)

#print axioms closedVActualReducedSeparatedSections
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
