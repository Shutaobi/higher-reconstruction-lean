import Mathlib.RingTheory.Ideal.Maps

/-! Read a kernel on the original source, using the exact generator
image of an actual ring equivalence. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u v w
variable {A : Type u} {P : Type v} {T : Type w} [CommRing A] [CommRing P] [CommRing T]

theorem actualWallPrincipalKernel_conjugate (e : A ≃+* P) (f : P →+* T) (r : A)
    (hf : RingHom.ker f = Ideal.span ({e r} : Set P)) :
    RingHom.ker (f.comp e.toRingHom) = Ideal.span ({r} : Set A) := by
  ext x
  have h : x ∈ RingHom.ker (f.comp e.toRingHom) ↔ e x ∈ RingHom.ker f :=
    Iff.rfl
  rw [h, hf, Ideal.mem_span_singleton', Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨e.symm y,e.injective ?_⟩
    rw [map_mul, e.apply_symm_apply, hy]
  · rintro ⟨y,hy⟩
    exact ⟨e y, (map_mul e y r).symm.trans (congrArg e hy)⟩

theorem actualWallPrincipalRegular_conjugate (e : A ≃+* P) (r : A)
    (hr : IsLeftRegular (e r)) : IsLeftRegular r := by
  intro x y h
  apply e.injective
  apply hr
  change e r * e x = e r * e y
  simpa only [map_mul] using congrArg e h

#print axioms actualWallPrincipalKernel_conjugate
#print axioms actualWallPrincipalRegular_conjugate
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
