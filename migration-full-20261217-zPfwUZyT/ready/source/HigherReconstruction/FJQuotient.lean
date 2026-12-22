import HigherReconstruction.FHChange

/-!
# The actual local ring after a cut, and its residual comparison
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u

variable {S R M Y : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [AddCommGroup Y] [Module S Y]
  [Module R Y] [IsScalarTower S R Y] {n : ℕ}


namespace Depth
variable [IsLocalRing S] {x : S}

def hyperplane (hx : Function.Injective (fun y : S => x*y)) :
    Hyp S (S ⧸ Ideal.span {x}) where
  w := x
  reg := hx
  onto := Ideal.Quotient.mk_surjective
  zero := by
    intro z
    rw [Ideal.Quotient.algebraMap_eq,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    exact ⟨fun ⟨y,h⟩ => ⟨y,h.symm⟩,fun ⟨y,h⟩ => ⟨y,h.symm⟩⟩

theorem quotient_local (hx : x ∈ maximalIdeal S) : IsLocalRing (S ⧸ Ideal.span {x}) := by
  have hs : Ideal.span {x} ≤ maximalIdeal S := by rwa [Ideal.span_singleton_le_iff_mem]
  have hI : Ideal.span {x} ≠ ⊤ := fun ht =>
    (maximalIdeal.isMaximal S).ne_top
      (top_unique (ht ▸ hs))
  letI := Ideal.Quotient.nontrivial hI
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  rcases isUnit_or_isUnit_one_sub_self r with h|h
  · exact Or.inl (h.map _)
  · exact Or.inr (by simpa only [map_sub,map_one] using h.map (Ideal.Quotient.mk (Ideal.span {x})))
end Depth

namespace Hyp
variable [IsLocalRing S] [IsLocalRing R] (h : Hyp S R)
include h

theorem preimage_max (x : S) :
    algebraMap S R x ∈ maximalIdeal R ↔ x ∈ maximalIdeal S := by
  change x ∈ Ideal.comap (algebraMap S R) (maximalIdeal R) ↔ _
  rw [eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ h.onto)]

theorem residue_iso :
    Nonempty ((S ⧸ maximalIdeal S) ≃ₗ[S] (R ⧸ maximalIdeal R)) := by
  let f := ((maximalIdeal R).mkQ.restrictScalars S).comp (Algebra.linearMap S R)
  have ho : Function.Surjective f := by
    intro y
    obtain ⟨r,rfl⟩ := (maximalIdeal R).mkQ_surjective y
    obtain ⟨x,rfl⟩ := h.onto r
    exact ⟨x,rfl⟩
  have he : maximalIdeal S = LinearMap.ker f := by
    ext x
    rw [←h.preimage_max]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  exact ⟨(Submodule.quotEquivOfEq _ _ he).trans (f.quotKerEquivOfSurjective ho)⟩

#print axioms preimage_max
#print axioms residue_iso
end Hyp
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

