import HROriginalKMActualClosedVNilAnnihilator
import HROriginalKMClosedVActualPolynomialRead

/-! The end charts have no nil generator. The quotient
representative calculation is made first in the small generic
polynomial ring before transporting to the actual field chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open HROriginalKMClosedVSpecialization HROriginalKMClosedVPolynomial
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K]

private theorem closedVEndEquation (r : Fin 5) (h : r=0 ∨ r=4) :
    closedVReducedEquation r (closedVp K) (closedVq K) =
      closedVPrincipalEquation r (closedVp K) (closedVq K) := by
  rcases h with h | h <;> subst r <;> rfl

private theorem closedVEndPolynomialZero (r : Fin 5) (h : r=0 ∨ r=4) :
    closedVHypersurfaceRead K r (closedVReducedEquation r (closedVp K) (closedVq K)) = 0 := by
  rw [closedVEndEquation K r h]
  change Ideal.Quotient.mk
    (Ideal.span {closedVPrincipalEquation r (closedVp K) (closedVq K)})
    (closedVPrincipalEquation r (closedVp K) (closedVq K)) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private theorem end_nil_eq_zero_via_equiv {A B : Type u} [CommRing A] [CommRing B]
    (E : A ≃+* B) (x : A) (h : E x = 0) : x = 0 :=
  E.injective (h.trans E.map_zero.symm)

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedVNilEndFieldRing (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

private theorem closedVNilEndGen (r : Fin 5) (hr : r=0 ∨ r=4) :
    (originalClosedVNilGenerator K c i hi r : ClosedVField K c i hi r) = 0 :=
  @end_nil_eq_zero_via_equiv (ClosedVField K c i hi r) (ClosedVHypersurface K r)
    (closedVNilEndFieldRing K c i hi r) (Ideal.Quotient.commRing _)
    (closedVActualFibreEquiv K c i hi r) (originalClosedVNilGenerator K c i hi r)
    ((originalClosedVNilGenerator_read K c i hi r).trans (closedVEndPolynomialZero K r hr))

theorem closedVNilGenerator_zero :
    (originalClosedVNilGenerator K c i hi 0 : ClosedVField K c i hi 0) = 0 :=
  closedVNilEndGen K c i hi 0 (Or.inl rfl)

theorem closedVNilGenerator_four :
    (originalClosedVNilGenerator K c i hi 4 : ClosedVField K c i hi 4) = 0 :=
  closedVNilEndGen K c i hi 4 (Or.inr rfl)

#print axioms closedVNilGenerator_zero
#print axioms closedVNilGenerator_four
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
