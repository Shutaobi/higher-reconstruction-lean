import D5ActualOriginalOldPuDilationSymmetric
import D5GeoKMUniversalFirstActualUCutForward

/-! Weights on the original wire polynomials P,Q,S and the literal
inhomogeneous term of the old U-chart relation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

theorem originalOldPuBaseDilation_P (s : Kˣ) :
    originalOldPuBaseDilation K s (oldUP K) =
      (MvPolynomial.C (s : K) : OldUBase K)^4 * oldUP K := by
  simp only [oldUP, map_add, map_sub, map_mul, map_pow, originalOldPuBaseDilation_Z,
    originalOldPuBaseDilation_sigma]
  ring

theorem originalOldPuBaseDilation_Q (s : Kˣ) :
    originalOldPuBaseDilation K s (oldUQ K) =
      (MvPolynomial.C (s : K) : OldUBase K)^5 * oldUQ K := by
  simp only [oldUQ, map_add, map_sub, map_mul, map_pow, originalOldPuBaseDilation_Z,
    originalOldPuBaseDilation_sigma]
  ring

theorem originalOldPuBaseDilation_S (s : Kˣ) :
    originalOldPuBaseDilation K s (oldUS K) =
      (MvPolynomial.C (s : K) : OldUBase K)^3 * oldUS K := by
  simp only [oldUS, map_sub, map_mul, originalOldPuBaseDilation_Z,
    originalOldPuBaseDilation_sigma, map_pow]
  ring

theorem originalOldPuBaseDilation_linearPayload (s : Kˣ) :
    originalOldPuBaseDilation K s (2 * (oldUP K + oldUV K * oldUQ K)) =
      (MvPolynomial.C (s : K) : OldUBase K)^4 * (2 * (oldUP K + oldUV K * oldUQ K)) := by
  let t : OldUBase K := MvPolynomial.C (s : K)
  let u' : OldUBase K := MvPolynomial.C ((s⁻¹ : Kˣ) : K)
  have hu : u' * t = 1 := by
    change MvPolynomial.C ((s⁻¹ : Kˣ) : K) * MvPolynomial.C (s : K) = (1 : OldUBase K)
    rw [← map_mul]
    simp
  have h : u' * t^5 = t^4 := by
    calc
      _ = (u' * t) * t^4 := by ring
      _ = _ := by rw [hu, one_mul]
  simp only [map_mul, map_add, map_ofNat, originalOldPuBaseDilation_P,
    originalOldPuBaseDilation_V, originalOldPuBaseDilation_Q]
  change 2 * (t^4 * oldUP K + (u' * oldUV K) * (t^5 * oldUQ K)) =
    t^4 * (2 * (oldUP K + oldUV K * oldUQ K))
  calc
    _ = 2 * (t^4 * oldUP K + (u' * t^5) * (oldUV K * oldUQ K)) := by ring
    _ = _ := by rw [h]; ring

#print axioms originalOldPuBaseDilation_P
#print axioms originalOldPuBaseDilation_Q
#print axioms originalOldPuBaseDilation_S
#print axioms originalOldPuBaseDilation_linearPayload
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
