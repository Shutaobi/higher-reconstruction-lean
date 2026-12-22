import HROriginalKMActualClosedVNilradical
import HROriginalKMClosedVActualPolynomialRead

/-! Reduction of the actual scheme-theoretic closed fibre on
each original V chart. The quotient map is the one from the
original chart ring by its verified nilradical. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMClosedVPolynomial HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (r : Fin 5)

local instance closedVActualRedRing : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

abbrev ClosedVActualReduced := ClosedVField K c i hi r ⧸ nilradical (ClosedVField K c i hi r)

abbrev ClosedVReducedPolyRing :=
  ClosedVPivotPoly K ⧸ Ideal.span {closedVReducedEquation r (closedVp K) (closedVq K)}

def closedVActualReducedRead : ClosedVPivotPoly K →+* ClosedVActualReduced K c i hi r :=
  (Ideal.Quotient.mk _).comp (closedVActualPolynomialRead K c i hi r)

private theorem actualClosedV_mappedNilIdeal (P : ClosedVPivotPoly K) :
    IsNilpotent (closedVActualPolynomialRead K c i hi r P) ↔
      P ∈ Ideal.span {closedVReducedEquation r (closedVp K) (closedVq K)} := by
  let E := closedVActualFibreEquiv K c i hi r
  let F := closedVActualPolynomialRead K c i hi r
  let I : Ideal (ClosedVPivotPoly K) := Ideal.span {closedVPrincipalEquation r (closedVp K) (closedVq K)}
  have he : E (F P) = Ideal.Quotient.mk I P := closedVActualPolynomialRead_equiv K c i hi r P
  have hJ : I.radical = Ideal.span {closedVReducedEquation r (closedVp K) (closedVq K)} :=
    closedVPrincipalIdeal_radical K r
  have h₀ : IsNilpotent (F P) ↔ P ∈ I.radical := by
    constructor
    · rintro ⟨n,h⟩
      refine ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
      rw [map_pow, ← he, ← E.map_pow, h, E.map_zero]
    · intro h
      obtain ⟨n,hn⟩ := h
      refine ⟨n, E.injective ?_⟩
      rw [E.map_pow, E.map_zero, he, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
  rw [h₀, hJ]

theorem closedVActualReducedRead_ker :
    RingHom.ker (closedVActualReducedRead K c i hi r) =
      Ideal.span {closedVReducedEquation r (closedVp K) (closedVq K)} := by
  ext P
  rw [RingHom.mem_ker]
  change Ideal.Quotient.mk (nilradical (ClosedVField K c i hi r))
    (closedVActualPolynomialRead K c i hi r P) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact actualClosedV_mappedNilIdeal K c i hi r P

def closedVActualReducedEquiv : ClosedVReducedPolyRing K r ≃+* ClosedVActualReduced K c i hi r :=
  (Ideal.quotEquivOfEq (closedVActualReducedRead_ker K c i hi r).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp (closedVActualPolynomialRead_surjective K c i hi r)))

theorem closedVActualReducedEquiv_reads (x : ClosedVPivotPoly K) :
    closedVActualReducedEquiv K c i hi r (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (closedVActualPolynomialRead K c i hi r x) :=
  rfl

#print axioms closedVActualReducedRead_ker
#print axioms closedVActualReducedEquiv
#print axioms closedVActualReducedEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
