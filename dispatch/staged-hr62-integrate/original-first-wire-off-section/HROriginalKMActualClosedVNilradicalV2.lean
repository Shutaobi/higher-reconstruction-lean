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
    have hJI : J = I.radical := (closedVPrincipalIdeal_radical K r).symm
    rw [hJI]
    constructor
    · rintro ⟨n,hn⟩
      refine ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
      rw [map_pow]
      exact hn
    · intro hx
      obtain ⟨n,hn⟩ := hx
      exact ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩
  have hJ : Ideal.map (Ideal.Quotient.mk I) J =
      Ideal.span {Ideal.Quotient.mk I (closedVReducedEquation r (closedVp K) (closedVq K))} := by
    change Ideal.map (Ideal.Quotient.mk I) (Ideal.span _) = _
    rw [Ideal.map_span, Set.image_singleton]
  rw [hJ] at h
  exact h'.trans h.symm

private theorem nil_span_transport {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (x n : A) (h : IsNilpotent (e x) ↔ e n ∣ e x) :
    IsNilpotent x ↔ n ∣ x := by
  have hn : IsNilpotent x ↔ IsNilpotent (e x) := by
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k, by rw [← e.map_pow, hk, e.map_zero]⟩
    · rintro ⟨k,hk⟩
      exact ⟨k, e.injective (by rwa [e.map_pow, e.map_zero])⟩
  rw [hn, h]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨e.symm y, e.injective (by rw [e.map_mul, e.apply_symm_apply]; exact hy)⟩
  · exact map_dvd e

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1) (r : Fin 5)
local notation "T" => originalChartFieldFibreRing c (originalPivotSurfaceScalar K r) i hi (residue c)

local instance originalClosedVNilradicalRing : CommRing T :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

def originalClosedVNilIdeal : Ideal T := Ideal.span {originalClosedVNilGenerator K c i hi r}

theorem originalClosedV_isNilpotent_iff (x : T) :
    IsNilpotent x ↔ x ∈ originalClosedVNilIdeal K c i hi r := by
  let e := closedVActualFibreEquiv K c i hi r
  let n := originalClosedVNilGenerator K c i hi r
  have hs : Function.Surjective (closedVHypersurfaceRead K r) := Ideal.Quotient.mk_surjective
  obtain ⟨y,hy⟩ := hs (e x)
  have h₀ : IsNilpotent (e x) ↔ e x ∈ Ideal.span {e n} := by
    have hn : e n = closedVHypersurfaceRead K r
        (closedVReducedEquation r (closedVp K) (closedVq K)) :=
      originalClosedVNilGenerator_read K c i hi r
    rw [hn, ← hy]
    exact closedVHypersurface_nil_iff K r y
  have h₁ : IsNilpotent (e x) ↔ e n ∣ e x :=
    h₀.trans Ideal.mem_span_singleton
  exact (nil_span_transport e x n h₁).trans Ideal.mem_span_singleton.symm

theorem originalClosedV_nilradical : nilradical T = originalClosedVNilIdeal K c i hi r := by
  ext x
  exact originalClosedV_isNilpotent_iff K c i hi r x

#print axioms closedVHypersurface_nil_iff
#print axioms originalClosedV_isNilpotent_iff
#print axioms originalClosedV_nilradical
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
