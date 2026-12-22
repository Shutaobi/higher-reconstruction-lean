import HROriginalKMClosedVNilPairSupport
import HROriginalKMClosedVActualPolynomialRead

/-! Both original independent projections have zero nil restriction
on a long overlap, and the outside whole charts are already reduced.
This gives vanishing on all other ordered Čech entries. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open HROriginalKMClosedVSpecialization HROriginalKMClosedVPolynomial
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMOriginalFieldFibrePairs
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem eq_zero_from_equiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (a : A) (h : e a = 0) : a = 0 :=
  e.injective (h.trans e.map_zero.symm)

theorem closedVNilGenerator_zero : originalClosedVNilGenerator K c i hi 0 = 0 := by
  have h : closedVHypersurfaceRead K 0 (closedVReducedEquation 0 (closedVp K) (closedVq K)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  exact eq_zero_from_equiv (closedVActualFibreEquiv K c i hi 0) _
    ((originalClosedVNilGenerator_read K c i hi 0).trans h)

theorem closedVNilGenerator_four : originalClosedVNilGenerator K c i hi 4 = 0 := by
  have h : closedVHypersurfaceRead K 4 (closedVReducedEquation 4 (closedVp K) (closedVq K)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  exact eq_zero_from_equiv (closedVActualFibreEquiv K c i hi 4) _
    ((originalClosedVNilGenerator_read K c i hi 4).trans h)

#print axioms closedVNilGenerator_zero
#print axioms closedVNilGenerator_four

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
