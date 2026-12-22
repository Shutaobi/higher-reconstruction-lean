import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! Under restriction of scalars from A to R, localizing at the image
of S is localization at S on the very same map and modules. The
denominator witnesses are lifted through the image, not renamed. -/
namespace HigherReconstruction.D5ActualAffine

theorem actualLocalizedModule_restrictBase
    {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
    (S : Submonoid R) (f : M →ₗ[A] N)
    (loc : IsLocalizedModule (Algebra.algebraMapSubmonoid A S) f) :
    IsLocalizedModule S (f.restrictScalars R) := by
  constructor
  · intro s
    let t : Algebra.algebraMapSubmonoid A S :=
      ⟨algebraMap R A (s : R), ⟨(s : R), s.property, rfl⟩⟩
    have unit : Function.Bijective (fun x : N => algebraMap R A (s : R) • x) :=
      (Module.End.isUnit_iff _).mp (loc.map_units t)
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun x : N => (s : R) • x)
    simpa only [IsScalarTower.algebraMap_smul A] using unit
  · intro y
    obtain ⟨⟨x, t⟩, ht⟩ := loc.surj y
    have mem := t.property
    change ∃ s ∈ S, algebraMap R A s = (t : A) at mem
    obtain ⟨s, hs, read⟩ := mem
    refine ⟨(x, ⟨s, hs⟩), ?_⟩
    change (t : A) • y = f x at ht
    change s • y = f x
    simpa only [← read, IsScalarTower.algebraMap_smul A] using ht
  · intro x y e
    have equal : f x = f y := e
    obtain ⟨t, ht⟩ := loc.exists_of_eq equal
    have mem := t.property
    change ∃ s ∈ S, algebraMap R A s = (t : A) at mem
    obtain ⟨s, hs, read⟩ := mem
    refine ⟨⟨s, hs⟩, ?_⟩
    change (t : A) • x = (t : A) • y at ht
    change s • x = s • y
    simpa only [← read, IsScalarTower.algebraMap_smul A] using ht

#print axioms actualLocalizedModule_restrictBase
end HigherReconstruction.D5ActualAffine
