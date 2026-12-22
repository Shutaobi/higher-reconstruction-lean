import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Away.Basic

/-! A principal localization is generated over its actual coefficient
ring by the single fraction 1/d. No nonzero assumption is needed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalFiniteType
universe u
variable {R : Type u} [CommRing R]

theorem originalPrincipalLocalization_finiteType (d : R) :
    (algebraMap R (Localization.Away d)).FiniteType := by
  let L := Localization.Away d
  let v : L := IsLocalization.Away.invSelf (S := L) d
  let g : Polynomial R →ₐ[R] L := Polynomial.aeval v
  have hunit : algebraMap R L d * v = 1 := IsLocalization.Away.mul_invSelf (S := L) d
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (S := L) d z
    have hn : algebraMap R L d ^ n * v ^ n = 1 := by
      rw [← mul_pow, hunit, one_pow]
    refine ⟨Polynomial.C a * Polynomial.X ^ n, ?_⟩
    change Polynomial.aeval v (Polynomial.C a * Polynomial.X ^ n) = z
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact (congrArg (fun x : L => x * v ^ n) h.symm).trans (by rw [mul_assoc, hn, mul_one])
  exact RingHom.finiteType_algebraMap.mpr (Algebra.FiniteType.of_surjective g hg)

#print axioms originalPrincipalLocalization_finiteType
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalFiniteType
