import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.RingTheory.Localization.Away.Basic

/-! Density of a nonzerodivisor principal open, and density detected
on the actual covering maps of a scheme. This is topological density,
not an assertion about schematic density of any independent image. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMDensityByCover
universe u v

theorem originalPrincipalOpen_dense_of_mul_injective {R : Type u} [CommRing R] (d : R)
    (hd : Function.Injective (fun z : R => d * z)) :
    Dense (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum R)) := by
  have hreg : d ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_right.mpr fun z h =>
    hd ((mul_comm d z).trans (h.trans (mul_zero d).symm))
  let f : R →+* Localization.Away d := algebraMap R (Localization.Away d)
  have hf : Function.Injective f :=
    IsLocalization.injective (S := Localization.Away d) (Submonoid.powers_le.mpr hreg)
  have hker : RingHom.ker f ≤ nilradical R := by
    intro x hx
    have hz : x = 0 := hf ((RingHom.mem_ker.mp hx).trans (map_zero f).symm)
    rw [hz]
    exact (nilradical R).zero_mem
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away d) d]
  change DenseRange (PrimeSpectrum.comap f)
  exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr hker

theorem originalDensity_of_openCover {X : Scheme.{u}} (C : Scheme.OpenCover.{v} X) (U : Set X)
    (h : ∀ a, Dense ((C.f a).base ⁻¹' U)) : Dense U := by
  intro y
  let a := C.idx y
  obtain ⟨z, hz⟩ := C.covers y
  let f := C.f a
  have hsub : f.base '' (f.base ⁻¹' U) ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hcont : Continuous f.base := f.base.hom.continuous
  have hz' : f.base z ∈ closure U :=
    closure_mono hsub (image_closure_subset_closure_image hcont
      ⟨z, h a z, rfl⟩)
  exact hz ▸ hz'

#print axioms originalPrincipalOpen_dense_of_mul_injective
#print axioms originalDensity_of_openCover
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMDensityByCover
