import HROriginalKMClosedVRadical
import HROriginalKMClosedVNilActualGlue

/-! The kernel of reduction on the genuine completed closed fibre is
exactly the displayed ideal, not just an ideal of nilpotent elements.
The transferred generators are the ones already checked on both
actual middle overlaps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open UniversalResidual GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMClosedVSpecialization HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K]

theorem closedVHypersurface_nil_iff (r : Fin 5) (x : ClosedVPivotPoly K) :
    IsNilpotent (closedVHypersurfaceRead K r x) ↔
      closedVHypersurfaceRead K r x ∈ Ideal.span
        {closedVHypersurfaceRead K r (closedVReducedEquation r (closedVp K) (closedVq K))} := by
  let I : Ideal (ClosedVPivotPoly K) := Ideal.span {closedVPrincipalEquation r (closedVp K) (closedVq K)}
  let J : Ideal (ClosedVPivotPoly K) := Ideal.span {closedVReducedEquation r (closedVp K) (closedVq K)}
  have h : Ideal.Quotient.mk I x ∈ Ideal.map (Ideal.Quotient.mk I) J ↔ x ∈ J :=
    Ideal.mem_quotient_iff_mem (closedVPrincipalIdeal_le_reduced K r)
  have h' : IsNilpotent (Ideal.Quotient.mk I x) ↔ x ∈ J := by
    rw [← closedVPrincipalIdeal_radical K r]
    constructor
    · rintro ⟨n,hn⟩
      exact Ideal.mem_radical.mpr ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_pow])⟩
    · intro hx
      obtain ⟨n,hn⟩ := Ideal.mem_radical.mp hx
      exact ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩
  have hJ : Ideal.map (Ideal.Quotient.mk I) J =
      Ideal.span {Ideal.Quotient.mk I (closedVReducedEquation r (closedVp K) (closedVq K))} := by
    change Ideal.map (Ideal.Quotient.mk I) (Ideal.span _) = _
    rw [Ideal.map_span, Set.image_singleton]
  rw [hJ] at h
  exact h'.trans h.symm

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1) (r : Fin 5)
local notation "T" => originalChartFieldFibreRing c (originalPivotSurfaceScalar K r) i hi (residue c)

local instance originalClosedVNilradicalRing : CommRing T :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

def originalClosedVNilIdeal : Ideal T := Ideal.span {originalClosedVNilGenerator K c i hi r}

theorem originalClosedV_isNilpotent_iff (x : T) :
    IsNilpotent x ↔ x ∈ originalClosedVNilIdeal K c i hi r := by
  let e := closedVActualFibreEquiv K c i hi r
  let J := originalClosedVNilIdeal K c i hi r
  have he : IsNilpotent x ↔ IsNilpotent (e x) := by
    constructor
    · rintro ⟨n,h⟩
      exact ⟨n, by rw [← e.map_pow, h, e.map_zero]⟩
    · rintro ⟨n,h⟩
      exact ⟨n, e.injective (by rwa [e.map_pow, e.map_zero])⟩
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (e x)
  change closedVHypersurfaceRead K r y = e x at hy
  have hJ : Ideal.map e.toRingHom J =
    Ideal.span {closedVHypersurfaceRead K r (closedVReducedEquation r (closedVp K) (closedVq K))} := by
    change Ideal.map e.toRingHom (Ideal.span _) = _
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {e (originalClosedVNilGenerator K c i hi r)} = _
    rw [originalClosedVNilGenerator_read]
  rw [he, ← hy, closedVHypersurface_nil_iff, hy, ← hJ]
  constructor
  · intro hx
    obtain ⟨z,hz,hzx⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hx
    exact e.injective hzx ▸ hz
  · exact Ideal.mem_map_of_mem _

theorem originalClosedV_nilradical : nilradical T = originalClosedVNilIdeal K c i hi r := by
  ext x
  exact originalClosedV_isNilpotent_iff K c i hi r x

#print axioms closedVHypersurface_nil_iff
#print axioms originalClosedV_isNilpotent_iff
#print axioms originalClosedV_nilradical
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
